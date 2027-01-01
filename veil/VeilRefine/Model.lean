module

public import Lean.Elab.Command
public import Veil
public meta import Lean.Elab.Frontend

public meta section

open Lean Elab Command

/-- The file `path` of the Veil that this package is built with. -/
def veilFile (path : String) : IO System.FilePath := do
  let some olean ← (← searchPathRef.get).findWithExt "olean" `Veil | throw (.userError "Veil isn't there")
  -- <Veil>/.lake/build/lib/lean/Veil.olean
  let some dir := (List.range 5).foldl (fun (d : Option System.FilePath) _ => d.bind (·.parent)) (some olean) | throw (.userError s!"Veil isn't built by Lake: {olean}")
  return dir / path

/-- `veil_model "Examples/TLA/Paxos.lean"` runs the commands of that file of Veil here, as they stand. The one thing that is added is a last `#gen_spec` with `veil.deferVCGeneration` off: the examples leave it for
later that Veil defines the model's transition system, `relationalTransitionSystem`. A `#model_check` is left out. The file can't just be imported, since Veil doesn't let an imported model be continued. -/
elab "veil_model " path:str : command => do
  let path ← veilFile path.getString
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (_, state, msgs) ← Parser.parseHeader input
  let run (c : Syntax) := withReader ({ · with fileName := path.toString, fileMap := input.fileMap }) (elabCommandTopLevel c)
  let mut (state, msgs) := (state, msgs)
  repeat
    let scope := (← get).scopes.head!
    let (c, state', msgs') := Parser.parseCommand input { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } state msgs
    (state, msgs) := (state', msgs')
    if Parser.isTerminalCommand c then break
    if (c.getSubstring?.map (·.trimLeft.toString)).any (·.startsWith "#model_check") then continue
    if c.isOfKind ``Parser.Command.end then
      run (← `(command| set_option $(mkIdent `veil.deferVCGeneration):ident false))
      run (← ofExcept (Parser.runParserCategory (← getEnv) `command "#gen_spec"))
    run c
  modify fun s => { s with messages := s.messages ++ msgs }

/-- `veil_step Paxos` turns a goal about `(Paxos.relationalTransitionSystem …).tr th s l t` into what the action does. After the proof in Veil's draft for refinement (verse-lab/veil#75).
`veil_step MultiPaxos [voteds]` also unfolds the ghost functions in the brackets. -/
syntax "veil_step " ident (" [" Parser.Tactic.simpLemma,* "]")? (Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| veil_step $m:ident $[[$gs,*]]? $[$loc]?) => do
    let sys := mkIdent (m.getId ++ `relationalTransitionSystem)
    let act := mkIdent (m.getId ++ `NextAct)
    let field := mkIdent (m.getId ++ `State.Label.toCodomain)
    let gs := gs.getD ⟨#[]⟩
    `(tactic|
      (simp only [$sys:ident, nextSimp, $act:ident, IsSubStateOf.getFrom, IsSubStateOf.setIn, instIsSubStateOfRefl, IsSubReaderOf.readFrom, instIsSubReaderOfRefl] $[$loc]?
       <;> try simp +instances only [nextSimp, IsSubStateOf.getFrom, instIsSubStateOfRefl, IsSubReaderOf.readFrom, instIsSubReaderOfRefl, Veil.CanonicalField.set, $field:ident, and_assoc, $gs,*] $[$loc]?))
