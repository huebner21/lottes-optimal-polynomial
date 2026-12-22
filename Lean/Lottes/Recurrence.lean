import Lottes.Optimizer
import Mathlib.Algebra.Polynomial.Roots

/-! # Evaluation at a fixed target degree

The normalization of every intermediate polynomial depends on the final degree.
We prove strict contraction on the first lobe by a finite cosine sum argument.
-/

noncomputable section

open Polynomial Real Set
namespace Lottes

variable {k j : ℕ}

def b (k j : ℕ) : ℝ := sin ((2 * (j : ℝ) + 1) * theta k)

def shifted (k : ℕ) : Polynomial ℝ :=
  1 - C (2 * w k ^ 2) - C (2 * s k) * X

def stage (k j : ℕ) : Polynomial ℝ :=
  C (w k / b k j) * (W j).comp (shifted k)

theorem b_zero (k : ℕ) : b k 0 = w k := by simp [b, w]

theorem b_last (k : ℕ) : b k k = 1 := by rw [b, theta_mul, Real.sin_pi_div_two]

theorem b_pos (hj : j ≤ k) : 0 < b k j :=
  contactAngle_sin_pos (k := k) ⟨j, by omega⟩

theorem b_step (k j : ℕ) :
    2 * b k (j+1) * (1 - 2 * w k ^ 2) = b k (j+2) + b k j := by
  unfold b w
  rw [← Real.cos_two_mul_eq_one_sub]
  let a := (2 * ((j + 1 : ℕ) : ℝ) + 1) * theta k
  rw [show (2 * ((j + 2 : ℕ) : ℝ) + 1) * theta k = a + 2 * theta k by
      unfold a; push_cast; ring,
    show (2 * (j : ℝ) + 1) * theta k = a - 2 * theta k by
      unfold a; push_cast; ring, sin_add, sin_sub]
  unfold a
  ring

theorem shifted_eval (k : ℕ) (x : ℝ) :
    (shifted k).eval x = 1 - 2 * (w k ^ 2 + s k * x) := by
  simp only [shifted, eval_sub, eval_C, eval_one, eval_mul, eval_X]
  ring

theorem stage_eval (k j : ℕ) (x : ℝ) :
    (stage k j).eval x = (w k / b k j) * (W j).eval (1 - 2 * (w k ^ 2 + s k * x)) := by
  rw [stage, eval_mul, eval_C, eval_comp, shifted_eval]

theorem stage_eval_zero (hj : j ≤ k) : (stage k j).eval 0 = 1 := by
  rw [stage_eval, mul_zero, add_zero, div_mul_eq_mul_div]
  unfold w
  rw [← Real.cos_two_mul_eq_one_sub, W_sin]
  exact div_self (b_pos hj).ne'

theorem stage_zero (k : ℕ) : stage k 0 = 1 := by
  rw [stage, W, ← b_zero, div_self (b_pos (Nat.zero_le k)).ne']
  simp

theorem stage_last (k : ℕ) : stage k k = optimizer k := by
  rw [stage, b_last, div_one]
  rfl

theorem stage_degree (k j : ℕ) : (stage k j).natDegree ≤ j := by
  unfold stage
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  have h : (shifted k).natDegree ≤ 1 := by
    unfold shifted
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_sub_le _ _).trans (by simp only [natDegree_C, natDegree_one]; decide)
    · simpa only [natDegree_X] using natDegree_C_mul_le (2 * s k) X
  exact (Nat.mul_le_mul (W_degree j) h).trans (by simp)

theorem stage_one (hk : 1 ≤ k) :
    stage k 1 = 1 - C (4 * s k * w k / b k 1) * X := by
  apply Polynomial.funext
  intro x
  have h := stage_eval_zero hk
  rw [stage_eval, W, eval_add, eval_one, eval_mul, eval_ofNat, eval_X] at h
  rw [stage_eval, W, eval_add, eval_one, eval_mul, eval_ofNat, eval_X,
    eval_sub, eval_one, eval_mul, eval_C, eval_X]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem stage_step (hj : j + 2 ≤ k) :
    stage k (j+2) =
      C (2 * b k (j+1) / b k (j+2)) * shifted k * stage k (j+1) -
      C (b k j / b k (j+2)) * stage k j := by
  have h0 := (b_pos (show j ≤ k by omega)).ne'
  have h1 := (b_pos (show j+1 ≤ k by omega)).ne'
  have h2 := (b_pos hj).ne'
  apply Polynomial.funext
  intro x
  simp only [eval_sub, eval_mul, eval_C, shifted_eval, stage_eval, W,
    eval_ofNat, eval_X]
  field_simp

/-- The residual-polynomial update in the form used for the vector iteration. -/
theorem stage_update (hj : j + 2 ≤ k) :
    stage k (j+2) = stage k (j+1) +
      C (b k j / b k (j+2)) * (stage k (j+1) - stage k j) -
      C (4 * s k * b k (j+1) / b k (j+2)) * X * stage k (j+1) := by
  rw [stage_step hj]
  apply Polynomial.funext
  intro x
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, shifted_eval]
  have hn := (b_pos hj).ne'
  field_simp
  linarith only [congrArg (fun y : ℝ => y * (stage k (j+1)).eval x) (b_step k j)]

private theorem W_diff {r : ℝ} (hr : 0 < sin r) (j : ℕ) :
    (W (j+1)).eval (cos (2 * r)) =
      (W j).eval (cos (2 * r)) + 2 * cos (2 * ((j : ℝ) + 1) * r) := by
  apply mul_left_cancel₀ hr.ne'
  rw [mul_add, W_sin, W_sin]
  let a := 2 * ((j : ℝ) + 1) * r
  rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) * r = a + r by unfold a; push_cast; ring,
    show (2 * (j : ℝ) + 1) * r = a - r by unfold a; ring, sin_add, sin_sub]
  unfold a
  ring

private theorem W_first_lobe {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (ht : t ≤ π / 2) (hj : 1 ≤ j) (hlt : (2 * (j : ℝ) + 1) * t ≤ π / 2) :
    (W j).eval (cos (2 * t)) < (W j).eval (cos (2 * r)) := by
  have ht' := hr.trans hrt
  have hs : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])
  have hs' : 0 < sin t := sin_pos_of_pos_of_lt_pi ht' (by linarith [pi_pos])
  induction j with
  | zero => omega
  | succ n ih =>
    rw [W_diff hs' n, W_diff hs n]
    have h : (W n).eval (cos (2 * t)) ≤ (W n).eval (cos (2 * r)) := by
      by_cases hn : n = 0
      · simp [hn, W]
      · apply (ih (by omega) ?_).le
        push_cast at hlt
        linarith
    have hc : cos (2 * ((n : ℝ) + 1) * t) < cos (2 * ((n : ℝ) + 1) * r) := by
      apply cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      · push_cast at hlt
        linarith [pi_pos]
      · exact mul_lt_mul_of_pos_left hrt (by positivity)
    linarith

private theorem W_at_theta (_hj : j ≤ k) :
    (W j).eval (cos (2 * theta k)) = b k j / w k := by
  have hw : 0 < w k := b_zero k ▸ b_pos (Nat.zero_le k)
  rw [eq_div_iff hw.ne', mul_comm]
  exact W_sin j (theta k)

private theorem W_abs_bound (hj : 1 ≤ j) (hjk : j ≤ k) {r : ℝ}
    (hl : theta k < r) (hu : r ≤ π / 2) :
    |(W j).eval (cos (2 * r))| < (W j).eval (cos (2 * theta k)) := by
  have hrs := (theta_pos k).trans hl
  have hs : 0 < sin r := sin_pos_of_pos_of_lt_pi hrs (by linarith [pi_pos])
  by_cases hr : r ≤ theta j
  · have hlt : (2 * (j : ℝ) + 1) * r ≤ π / 2 := by
      rw [← theta_mul j]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    have hpos : 0 < (W j).eval (cos (2 * r)) := by
      apply pos_of_mul_pos_right _ hs.le
      rw [W_sin]
      exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    rw [abs_of_pos hpos]
    exact W_first_lobe (theta_pos k) hl hu hj hlt
  · have hsj : sin (theta j) < sin r :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [theta_pos j, pi_pos]) hu (lt_of_not_ge hr)
    have hW : |(W j).eval (cos (2 * r))| < (W j).eval (cos (2 * theta j)) := by
      rw [W_at_theta (le_refl j), b_last]
      have h := abs_sin_le_one ((2 * (j : ℝ) + 1) * r)
      rw [← W_sin, abs_mul, abs_of_pos hs] at h
      exact lt_of_le_of_lt ((le_div_iff₀' hs).mpr h) (one_div_lt_one_div_of_lt (w_pos hj) hsj)
    have hkj : theta k ≤ theta j := by
      unfold theta
      have hh : (j : ℝ) ≤ k := by exact_mod_cast hjk
      exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
    rcases hkj.eq_or_lt with he|hlt
    · rwa [he]
    · exact hW.trans (W_first_lobe (theta_pos k) hlt (theta_lt hj).le hj (theta_mul j).le)

/-- Each step is a strict contraction of the initial scalar error. -/
theorem stage_contract (hj : 1 ≤ j) (hjk : j ≤ k) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    |(stage k j).eval x| < 1 := by
  have hk := hj.trans hjk
  let y := w k ^ 2 + s k * x
  have hw := w_pos hk
  have hy : w k ^ 2 < y := lt_add_of_pos_right _ (mul_pos (s_pos hk) hx.1)
  have hy1 : y ≤ 1 := by
    have hh := mul_le_of_le_one_right (s_pos hk).le hx.2
    unfold y
    exact (add_le_add_right hh _).trans (by unfold s; linarith)
  have hyr : w k < √y := by
    apply (sq_lt_sq₀ hw.le (sqrt_nonneg _)).mp
    rwa [sq_sqrt ((sq_nonneg _).trans hy.le)]
  let r := arcsin √y
  have hu := Real.sqrt_le_one.mpr hy1
  have hl : theta k < r := by
    have h := arcsin_lt_arcsin (by linarith : -1 ≤ w k) hyr hu
    unfold w at h
    rwa [arcsin_sin (by linarith [theta_pos k, pi_pos]) (theta_lt hk).le] at h
  have hr : w k ^ 2 + s k * x = sin r ^ 2 := by
    unfold r
    rw [sin_arcsin (by linarith [sqrt_nonneg y]) hu, sq_sqrt ((sq_nonneg _).trans hy.le)]
  have h := W_abs_bound hj hjk hl (arcsin_le_pi_div_two _)
  rw [W_at_theta hjk] at h
  rw [stage_eval, hr, ← cos_two_mul_eq_one_sub, abs_mul,
    abs_of_pos (div_pos hw (b_pos hjk)), div_mul_eq_mul_div,
    div_lt_one (b_pos hjk)]
  exact (lt_div_iff₀' hw).mp h

end Lottes
