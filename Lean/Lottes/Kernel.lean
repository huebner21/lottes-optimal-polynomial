import Lottes.Recurrence

/-! # The polynomial response to one perturbation

The second-kind recurrence preserves a quadratic form. Its invariant gives
the bound on the entire closed spectral interval, including both endpoints.
-/

noncomputable section

open Polynomial Set Real
namespace Lottes

/-- Chebyshev polynomials of the second kind. -/
def U : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 2 * X
  | n+2 => 2 * X * U (n+1) - U n

theorem U_eval_step (t : ℝ) (n : ℕ) :
    (U (n+2)).eval t = 2 * t * (U (n+1)).eval t - (U n).eval t := by
  rw [U, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]

theorem U_energy (t : ℝ) (n : ℕ) :
    (U (n+1)).eval t ^ 2 + (U n).eval t ^ 2 -
      2 * t * (U (n+1)).eval t * (U n).eval t = 1 := by
  induction n with
  | zero => simp [U]; ring
  | succ n ih =>
    rw [U_eval_step]
    linarith only [ih]

theorem U_bound {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    |(U n).eval t| ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have aux (a b : ℝ) : t * a * b ≤ |a| * |b| := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht)) (abs_nonneg _)
    have h : (|(U (n+1)).eval t| - |(U n).eval t|) ^ 2 ≤ 1 := by
      rw [sub_sq, sq_abs, sq_abs]
      linarith only [U_energy t n, aux ((U (n+1)).eval t) ((U n).eval t)]
    push_cast
    nlinarith only [ih, h, sq_nonneg (|(U (n+1)).eval t| - |(U n).eval t| - 1)]

theorem U_neg_one (n : ℕ) : (U n).eval (-1) = (-1 : ℝ)^n * ((n : ℝ)+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => norm_num [U]
  | more n h0 h1 =>
    rw [U_eval_step, h1, h0, pow_add, pow_succ]
    push_cast
    ring

/-- Polynomial in the original spectral variable x of BA. -/
def kernel (k n : ℕ) : Polynomial ℝ := (U n).comp (shifted k)

theorem kernel_zero (k : ℕ) : kernel k 0 = 1 := by simp [kernel, U]

theorem kernel_one (k : ℕ) : kernel k 1 = C 2 * shifted k := by
  apply Polynomial.funext
  intro t
  simp [kernel, U]

theorem kernel_step (k n : ℕ) :
    kernel k (n+2) = C 2 * shifted k * kernel k (n+1) - kernel k n := by
  apply Polynomial.funext
  intro t
  simp only [kernel, eval_comp, U_eval_step, eval_sub, eval_mul, eval_C]

theorem kernel_bound {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |(kernel k n).eval x| ≤ (n : ℝ) + 1 := by
  rw [kernel, eval_comp, shifted_eval]
  apply U_bound
  have ha := mul_le_of_le_one_right (s_pos hk).le hx.2
  have hb := mul_nonneg (s_pos hk).le hx.1
  unfold s at *
  constructor <;> linarith [sq_nonneg (w k)]

theorem kernel_at_one (k n : ℕ) :
    (kernel k n).eval 1 = (-1 : ℝ)^n * ((n : ℝ)+1) := by
  rw [kernel, eval_comp, shifted_eval, show 1 - 2 * (w k ^ 2 + s k * 1) = -1 by
    unfold s; ring, U_neg_one]

end Lottes
