module

public import Std.Data.ExtHashMap
public import Std.Data.ExtHashSet
public meta import Lean

public meta section

/-! # The theorems of a type of Lean's library, for one of ours

`mirror_theorems` states each theorem about a type `S` for a type `T` of our own. It needs a function `f : T → S` and, for each operation, the law that `f` keeps
it, such as `(f m).insert k v = f (m.insert k v)`. Then a theorem about all `s : S` holds for `f m`, and rewriting by the laws moves every `f` out of its statement. A theorem
in which one stays, because `T` has no such operation, is left out. This is how Isabelle's Transfer package works.

The new theorem has the words of the old one, so a proof about a `Std.HashMap` still holds when the type is another one. It is also a rule of `simp` or `grind` where the old one is. -/

open Lean Meta Elab Command

namespace Flat.Mirror

initialize registerTraceClass `Flat.mirror

/-- Whether `S` occurs outside of proofs, where `isS` says which constants belong to it. -/
partial def mentions (isS : Name → Bool) (e : Expr) : MetaM Bool := do
  if (e.find? fun e => e.isConst && isS e.constName!).isNone then return false
  if ← isProof e then return false
  match e with
  | .app f a => return (← mentions isS f) || (← mentions isS a)
  | .lam n t b i | .forallE n t b i => return (← mentions isS t) || (← withLocalDecl n i t fun x => mentions isS (b.instantiate1 x))
  | .letE n t v b _ => return (← mentions isS t) || (← mentions isS v) || (← withLetDecl n t v fun x => mentions isS (b.instantiate1 x))
  | .mdata _ e | .proj _ _ e => mentions isS e
  | _ => return true

structure Config where
  /-- The type `S` with its arguments. -/
  source : Expr
  /-- `T` with its arguments. -/
  target : Expr
  /-- From `T` to `S`. -/
  map : Expr
  laws : Simp.Context
  params : Array Expr

/-- `e` with a hypothesis in place of every other proof of the same fact. The laws leave such proofs behind, and a rule that names one would not find its own hypothesis. -/
def useHypotheses (e : Expr) : MetaM Expr := transform e (pre := fun e => do
  if e.isFVar || !(← isProof e) then return .continue
  let t ← inferType e
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← withReducible (isDefEq t d.type) then return .done d.toExpr
  return .continue)

/-- The theorem `n` about `S` for `T`, as its statement and proof, or `none` if it speaks of something that `T` does not have. -/
def Config.translate (c : Config) (n : Name) : MetaM (Option (Expr × Expr)) := do
  let info ← getConstInfo n
  let root := c.source.getAppFn.constName!
  let env ← getEnv
  let isS (n : Name) := root.isPrefixOf n && !isMatcherCore env n
  let us := info.levelParams.map fun _ => Level.zero
  let move (e : Expr) : MetaM Simp.Result := return (← simp e c.laws).1
  let some (ty, e) ← (do
    let mut ty := info.instantiateTypeLevelParams us
    let mut e := mkConst n us
    for a in c.source.getAppArgs do
      let .forallE _ d b _ := ty | return none
      unless ← isDefEq d (← inferType a) do return none
      ty := b.instantiate1 a
      e := mkApp e a
    return some (ty, e) : MetaM (Option (Expr × Expr))) | return none
  let rec go (ty e : Expr) (xs : Array Expr) (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
    match fuel, ty with
    | fuel + 1, .forallE x d b i =>
      if i.isInstImplicit then if let some inst ← synthInstance? d then return ← go (b.instantiate1 inst) (mkApp e inst) xs fuel
      if ← isDefEq d c.source then
        return ← withLocalDecl x i c.target fun m => do
          let s := (mkApp c.map m).headBeta
          go (b.instantiate1 s) (mkApp e s) (xs.push m) fuel
      let r ← if (d.find? (·.isConstOf root)).isSome || d.hasAnyFVar (fun x => xs.any (·.fvarId! == x)) && (← isProp d) then move d else pure { expr := d }
      if ← mentions isS r.expr then return none
      withLocalDecl x i r.expr fun h => do
        let p ← match r.proof? with
          | some p => mkEqMPR p h
          | none => pure h
        go (b.instantiate1 p) (mkApp e p) (xs.push h) fuel
    | _, _ => do
      let r ← move ty
      if ← mentions isS r.expr then return none
      let p ← match r.proof? with
        | some p => mkEqMP p e
        | none => pure e
      let r := { r with expr := ← useHypotheses r.expr }
      let xs := c.params ++ xs
      -- Only the parameters that the theorem needs.
      let vars (e : Expr) : Array FVarId := (collectFVars {} e).fvarIds
      let mut used := vars (← instantiateMVars p) ++ vars r.expr
      let mut back := #[]
      for x in xs.reverse do
        if used.contains x.fvarId! || !c.params.contains x then
          back := back.push x
          used := used ++ vars (← inferType x)
      let keep := back.reverse
      return some (← instantiateMVars (← mkForallFVars keep r.expr), ← instantiateMVars (← mkLambdaFVars keep p))
  withNewMCtxDepth <| go ty e #[] 60

def isSimp (n : Name) : MetaM Bool := return (← getSimpTheorems).isLemma (.decl n)
def grindRules (n : Name) : MetaM (List Grind.EMatchTheorem) := return (← Grind.grindExt.getEMatchTheorems).find (.decl n)

/-- Make `new` a rule of `simp` and `grind` where `old` is one. -/
def copyAttributes (old new : Name) : MetaM Unit := withDeclNameForAuxNaming new do
  if (← isSimp old) && !(← isSimp new) then addSimpTheorem simpExtension new (post := true) (inv := false) .global (prio := eval_prio default)
  if (← grindRules new).isEmpty then
    for thm in ← grindRules old do
      -- A `user` pattern is written by hand and names the constants of the old type.
      unless thm.kind matches .user | .eqBwd do Grind.grindExt.addEMatchAttr new .global thm.kind (← Grind.getGlobalSymbolPriorities)

/-- The theorems whose name is that of `type` and one more word. -/
def theoremsOf (env : Environment) (type : Name) : Array Name :=
  (env.constants.fold (init := #[]) fun all n _ => if n.getPrefix == type && wasOriginallyTheorem env n && !n.isInternal && !Linter.isDeprecated env n then all.push n else all).qsort Name.lt

/-- `attributes_from Std.HashMap for RowMap`: each theorem about a `RowMap` is a rule of `simp` and `grind` where the one with its name about a `HashMap` is. -/
elab "attributes_from " old:ident " for " new:ident : command => liftTermElabM do
  let env ← getEnv
  let old ← realizeGlobalConstNoOverloadWithInfo old
  let new ← realizeGlobalConstNoOverloadWithInfo new
  for n in theoremsOf env old do
    let mine := n.replacePrefix old new
    if env.contains mine then copyAttributes n mine

/-- `mirror_theorems RowMap κ ν from Std.ExtHashMap κ ν, Std.HashMap by toExt using [laws]`, among the variables of a section. A theorem that `HashMap` has too gets its attributes
from there. `set_option trace.Flat.mirror true in` shows which theorems
are left out. -/
elab "mirror_theorems " t:term " from " s:term ", " like:ident " by " f:term " using " "[" laws:ident,* "]" : command => do
  runTermElabM fun params => do
    let source ← instantiateMVars (← Term.elabType s)
    let target ← instantiateMVars (← Term.elabType t)
    let map ← instantiateMVars (← Term.elabTermEnsuringType f (← mkArrow target source))
    Term.synthesizeSyntheticMVarsNoPostponing
    let mut thms : SimpTheorems := {}
    for l in laws.getElems do thms ← thms.addConst (← realizeGlobalConstNoOverloadWithInfo l)
    let laws ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, implicitDefEqProofs := false }) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let c : Config := { source := ← instantiateMVars source, target := ← instantiateMVars target, map := ← instantiateMVars map, laws, params }
    let from_ := source.getAppFn.constName!
    let to := target.getAppFn.constName!
    let env ← getEnv
    let like ← realizeGlobalConstNoOverloadWithInfo like
    let mut made : Nat := 0
    let mut skipped := #[]
    let mut there := #[]
    for n in theoremsOf env from_ do
      let short := n.replacePrefix from_ .anonymous
      let new := to ++ short
      if (← getEnv).contains new then there := there.push short; continue
      let some (type, value) ← (try c.translate n catch e => do trace[Flat.mirror] "{n}: {e.toMessageData}"; return none) | skipped := skipped.push short; continue
      addDecl <| .thmDecl { name := new, levelParams := [], type, value }
      copyAttributes (if env.contains (like ++ short) then like ++ short else n) new
      made := made + 1
    trace[Flat.mirror] "{made.repr} theorems, {skipped.size.repr} not: {skipped.toList}, {there.size.repr} there: {there.toList}"

end Flat.Mirror
