import Lottes.Iteration
import Lottes.Kernel

/-! # Exact propagation of additive perturbations
An index i in a sum over range n labels the update i + 1.
-/

noncomputable section

open Polynomial Finset
namespace Lottes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {k j : ℕ}

def impulse (k : ℕ) (M : Module.End ℝ E) (d : ℕ → E) (i n : ℕ) : E :=
  b k (i+1) • (aeval M (kernel k n)) (d (i+1))

def response (k : ℕ) (M : Module.End ℝ E) (d : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ range n, impulse k M d i (n - 1 - i)

theorem impulse_zero (k : ℕ) (M : Module.End ℝ E) (d : ℕ → E) (i : ℕ) :
    impulse k M d i 0 = b k (i+1) • d (i+1) := by
  rw [impulse, kernel_zero, map_one, Module.End.one_apply]

theorem impulse_one (k : ℕ) (M : Module.End ℝ E) (d : ℕ → E) (i : ℕ) :
    impulse k M d i 1 = (aeval M (C 2 * shifted k)) (impulse k M d i 0) := by
  rw [impulse_zero, impulse, kernel_one, map_smul]

theorem impulse_step (k : ℕ) (M : Module.End ℝ E) (d : ℕ → E) (i n : ℕ) :
    impulse k M d i (n+2) =
      (aeval M (C 2 * shifted k)) (impulse k M d i (n+1)) - impulse k M d i n := by
  unfold impulse
  rw [kernel_step, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply,
    smul_sub, map_smul]

theorem response_step (k : ℕ) (M : Module.End ℝ E) (d : ℕ → E) (n : ℕ) :
    response k M d (n+2) =
      (aeval M (C 2 * shifted k)) (response k M d (n+1)) -
        response k M d n + b k (n+2) • d (n+2) := by
  unfold response
  rw [sum_range_succ, sum_range_succ, sum_range_succ (n := n)]
  simp only [Nat.add_sub_cancel, Nat.sub_self, show n + 2 - 1 = n + 1 by omega,
    show n + 1 - n = 1 by omega, impulse_zero, map_add, map_sum]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 2
  · apply Finset.sum_congr rfl
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [show n + 1 - i = n - 1 - i + 2 by omega,
      show n - i = n - 1 - i + 1 by omega, impulse_step]
  · simpa only [impulse_zero] using impulse_one k M d n

theorem scaledError_eq (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) (hj : j ≤ k) :
    scaledError k M g u₀ d j = response k M d j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [scaledError_zero, response]
  | one => simp [scaledError_one, response, impulse_zero]
  | more n h0 h1 =>
    rw [scaledError_step M g u₀ d hj, response_step, h0 (by omega), h1 (by omega)]

/-- The superposition formula at the target degree, where b_k = 1. -/
theorem forced_solution (k : ℕ) (M : Module.End ℝ E) (g u₀ : E) (d : ℕ → E) :
    iterate k M g u₀ d k - iterate k M g u₀ 0 k =
      ∑ i ∈ range k, b k (i+1) • (aeval M (kernel k (k - 1 - i))) (d (i+1)) := by
  simpa only [scaledError, b_last, one_smul, response, impulse] using
    scaledError_eq M g u₀ d (le_refl k)

end Lottes
