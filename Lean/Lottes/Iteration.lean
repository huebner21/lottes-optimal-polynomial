import Lottes.Recurrence
import Mathlib.Tactic.Module

/-! # The vector iteration

Take M = BA and g = Bf. The term d i enters immediately after update i.
The index zero is the initial iterate, so d 0 is ignored.
-/

noncomputable section

open Polynomial
namespace Lottes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {k j : ℕ}

def iterate (k : ℕ) (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) : ℕ → E
  | 0 => u₀
  | 1 => u₀ + (4 * s k * w k / b k 1) • (g - M u₀) + d 1
  | j+2 =>
    let u := iterate k M g u₀ d (j+1)
    u + (b k j / b k (j+2)) • (u - iterate k M g u₀ d j) +
      (4 * s k * b k (j+1) / b k (j+2)) • (g - M u) + d (j+2)

theorem aeval_C_apply (M : Module.End ℝ E) (a : ℝ) (v : E) :
    (aeval M (C a)) v = a • v := by
  rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

/-- At each step the error in exact arithmetic is the stage polynomial on BA. -/
theorem iterate_exact (M : Module.End ℝ E) (g u₀ u : E) (hu : M u = g) (hj : j ≤ k) :
    iterate k M g u₀ 0 j - u = (aeval M (stage k j)) (u₀ - u) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [iterate, stage_zero]
  | one =>
    rw [iterate, stage_one hj, map_sub (aeval (R := ℝ) M), map_one, map_mul, aeval_X,
      LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      aeval_C_apply, map_sub, hu]
    simp only [Pi.zero_apply]
    module
  | more n h0 h1 =>
    have he := h0 (by omega)
    have he' := h1 (by omega)
    rw [iterate, stage_update hj]
    simp only [Pi.zero_apply, map_sub (aeval (R := ℝ) M), map_mul, map_add (aeval (R := ℝ) M),
      aeval_X, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, aeval_C_apply,
      ← he, ← he', map_sub M, hu]
    module

theorem iterate_final (k : ℕ) (M : Module.End ℝ E) (g u₀ u : E) (hu : M u = g) :
    iterate k M g u₀ 0 k - u = (aeval M (optimizer k)) (u₀ - u) := by
  rw [iterate_exact M g u₀ u hu (le_refl k), stage_last]

/-- Difference between the perturbed and exact trajectories, scaled by b_j. -/
def scaledError (k : ℕ) (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) (j : ℕ) : E :=
  b k j • (iterate k M g u₀ d j - iterate k M g u₀ 0 j)

theorem scaledError_zero (k : ℕ) (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) :
    scaledError k M g u₀ d 0 = 0 := by simp [scaledError, iterate]

theorem scaledError_one (k : ℕ) (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) :
    scaledError k M g u₀ d 1 = b k 1 • d 1 := by simp [scaledError, iterate]

theorem scaledError_step (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) (hj : j+2 ≤ k) :
    scaledError k M g u₀ d (j+2) =
      (aeval M (C 2 * shifted k)) (scaledError k M g u₀ d (j+1)) -
        scaledError k M g u₀ d j + b k (j+2) • d (j+2) := by
  unfold scaledError
  simp only [iterate]
  have hn := (b_pos hj).ne'
  simp only [Pi.zero_apply, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hn]
  simp only [shifted, map_mul, map_sub, map_one, aeval_X, Module.End.mul_apply,
    Module.End.one_apply, LinearMap.sub_apply, aeval_C_apply, map_smul]
  have h := b_step k j
  have hc : b k (j+2) = 2 * b k (j+1) * (1 - 2 * w k ^ 2) - b k j := by linarith
  rw [hc]
  module

end Lottes

