import Lottes.VCycle
import Lottes.Cotangent

/-! The two maxima in Corollary 2 and Lottes (18) on the same hierarchy.
The list records pairs (approximation constant, degree) fine to coarse.
Zero constants and an empty hierarchy are allowed. -/
noncomputable section
namespace Lottes
open Real
open ContinuousLinearMap (adjoint)

def relaxed (C : ℝ) (k : ℕ) := C / (C + (4 * (2 * (k:ℝ) + 1)^2/π^2 - 2/3))

def worst (f : ℝ → ℕ → ℝ) : List (ℝ × ℕ) → ℝ
  | [] => 0
  | (C,k) :: xs => max (f C k) (worst f xs)

inductive Cycle : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], (V →L[ℝ] V) → List (ℝ × ℕ) → Prop where
  | exactSolve {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
      Cycle (0 : E →L[ℝ] E) []
  | step {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      {T : Module.End ℝ E} {P : F →L[ℝ] E} {C : ℝ} {k : ℕ}
      {H : F →L[ℝ] F} {xs : List (ℝ × ℕ)}
      (h : Level T P C) (hk : 1 ≤ k) (rec : Cycle H xs) :
      Cycle (down T P k H) ((C,k) :: xs)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E →L[ℝ] E} {xs : List (ℝ × ℕ)}

theorem Cycle.bounds (h : Cycle H xs) :
    Half H (worst factor xs) ∧ worst factor xs ≤ worst relaxed xs ∧ worst relaxed xs < 1 := by
  induction h with
  | exactSolve => exact ⟨Half.exactSolve,le_rfl,zero_lt_one⟩
  | @step _ _ _ _ _ _ _ _ T P C k H xs h hk _ ih =>
    have hC := h.constant
    have hl : factor C k ≤ relaxed C k := by
      rcases hC.eq_or_lt with he|hp
      · simp [← he, factor, relaxed]
      · exact (conjectured_factor hk hp).le
    have hr : relaxed C k < 1 := by
      have hh := conjectured_denominator_pos hk
      exact (div_lt_one (add_pos_of_nonneg_of_pos hC hh)).mpr (by linarith only [hh])
    exact ⟨Half.step h hk ih.1, max_le_max hl ih.2.1, max_lt hr ih.2.2⟩

theorem conjecture_3_5 (h : Cycle H xs) :
    ‖(adjoint H).comp H‖ = ‖H‖^2 ∧ ‖H‖^2 ≤ worst factor xs ∧
      worst factor xs ≤ worst relaxed xs ∧ worst relaxed xs < 1 := by
  obtain ⟨hh,hb⟩ := h.bounds
  obtain ⟨he,hq,_⟩ := symmetric_vcycle hh
  exact ⟨he,hq,hb⟩

end Lottes
