import Lean.Elab.Tactic.Decide

open Lean Elab Tactic Meta
/-- Test a closed equality by asking the kernel to check the reflexivity
proof. This is the same auxiliary-lemma mechanism as decide +kernel.
There is no native evaluation. -/
elab "kernel_rfl" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, _, rhs) := tgt.eq? | throwError "expected equality"
  if tgt.hasFVar || tgt.hasMVar then throwError "expected a closed equality"
  let proof ← mkEqRefl rhs
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] tgt proof
  closeMainGoalUsing `kernel_rfl fun _ _ => pure (mkConst name)
