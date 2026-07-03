module

public import InterpretabilityLogicArchive.Veltman.AxiomM₀

@[expose] public section

namespace LO.InterpretabilityLogic

open Veltman


namespace Veltman

protected class Frame.IsIL_M₀ (F : Veltman.Frame) extends F.IsIL, F.HasAxiomM₀
protected abbrev FrameClass.IL_M₀ : FrameClass := { F | F.IsIL_M₀ }

instance : trivialFrame.IsIL_M₀ where
  S_M₀ := by tauto

end Veltman


open Hilbert.Basic

namespace IL_M₀

instance Veltman.sound : Sound InterpretabilityLogic.IL_M₀ FrameClass.IL_M₀ := by
  apply Veltman.instFrameClassSound;
  constructor;
  intro φ hφ F hF;
  replace hF := Set.mem_setOf_eq.mp hF;
  rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp;

instance : Entailment.Consistent InterpretabilityLogic.IL_M₀ := Veltman.consistent_of_sound_frameclass FrameClass.IL_M₀ $ by
  use Veltman.trivialFrame;
  apply Set.mem_setOf_eq.mpr;
  infer_instance;

end IL_M₀

instance : InterpretabilityLogic.IL ⪱ InterpretabilityLogic.IL_M₀ := by
  constructor;
  . apply weakerThan_of_subset_axioms;
    simp;
  . apply Entailment.not_weakerThan_iff.mpr;
    use (Axioms.M₀ (.atom 0) (.atom 1) (.atom 2));
    constructor;
    . simp;
    . apply Sound.not_provable_of_countermodel (𝓜 := Veltman.FrameClass.IL);
      apply Veltman.not_validOnFrameClass_of_exists_frame;
      let F : Veltman.Frame :=  {
        toKripkeFrame := {
          World := Fin 5
          Rel x y := (x = 0 ∧ 0 < y) ∨ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4)
        }
        isGL := Modal.Kripke.Frame.isGL_of_isFiniteGL {
          trans := by omega;
          irrefl := by omega;
        }
        S w x y :=
          (w = 0 ∧ 1 ≤ x ∧ x ≤ y) ∨
          (w = 1 ∧ x = 2 ∧ y = 2) ∨
          (w = 3 ∧ x = 4 ∧ y = 4)
        S_cond := by grind;
      }
      have : F.IsIL := {
        S_J1 := by dsimp [F]; omega;
        S_J2 {w x y z} := by dsimp [F]; omega;
        S_J4 {w x y} := by dsimp [F]; omega;
        S_J5 {w x y} := by dsimp [F]; omega;
      }
      use F;
      constructor;
      . apply Set.mem_setOf_eq.mpr;
        constructor;
      . by_contra hC;
        have : F.Rel' 1 4 := Veltman.Frame.HasAxiomM₀.of_validate_axiomM₀ hC |>.S_M₀ (a := 0) (c := 2) (d := 3) (by tauto) (by tauto) (by tauto) (by tauto);
        grind;

end LO.InterpretabilityLogic
end
