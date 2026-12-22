import Lottes.WeightSeries

/-! # Increment weights and a degree-independent certified approximation -/
noncomputable section
namespace Lottes.Weight
open Finset

variable {k i j : ℕ}

/-- Coefficients in the normalized basis. -/
def a (k i : ℕ) := w k * d i * entry k i

/-- Prefix-sum form of Lottes's increment weights, including β₀ = 1. -/
def beta (k j : ℕ) := 1 - ∑ i ∈ range j, a k i

/-- R steps of the vector recurrence from v_zero and v_succ. -/
def approx (k j R : ℕ) := 1 - w k * ∑ i ∈ range j, d i * tail k i R

theorem beta_zero (k : ℕ) : beta k 0 = 1 := by simp [beta]

theorem beta_step (k i : ℕ) : beta k (i+1) = beta k i - a k i := by
  rw [beta, beta, sum_range_succ]; ring

theorem beta_lt_step (hk : 0 < k) (hi : i < k) : beta k i < beta k (i+1) := by
  rw [beta_step]
  have hn : a k i < 0 := (mul_neg_of_pos_of_neg (mul_pos (w_gt hk) (d_pos i))
    (entry_bounds hk hi).2)
  linarith

theorem beta_lt (hk : 0 < k) (hij : i < j) (hj : j ≤ k) : beta k i < beta k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl | hl
    · exact beta_lt_step hk hj
    · exact (ih hl (by omega)).trans (beta_lt_step hk hj)

theorem beta_first (hk : 0 < k) : 1 < beta k 1 ∧ beta k 1 ≤ 1 + w k * h k := by
  have he := (entry_bounds hk hk).1
  have hp := mul_le_mul_of_nonneg_left he (w_gt hk).le
  have hl := beta_lt_step hk hk
  rw [beta_zero] at hl
  refine ⟨hl, ?_⟩
  rw [beta_step, beta_zero, a]
  norm_num [d] at hp ⊢
  linarith

/-- Corollary 5. The error alternates in sign and is strictly smaller
than the reciprocal factorial for every target degree. -/
theorem signed_error (hk : 0 < k) (hj : j ≤ k) (R : ℕ) :
    0 ≤ (-1 : ℝ)^R * (beta k j - approx k j R) ∧
    (-1 : ℝ)^R * (beta k j - approx k j R) < 1 / ((R+1).factorial : ℝ) := by
  have he : (-1 : ℝ)^R * (beta k j - approx k j R) =
      ∑ i ∈ range j, w k * d i * ((-1 : ℝ)^R * (tail k i R - entry k i)) := by
    unfold beta approx a
    rw [sub_sub_sub_cancel_left, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hw := w_gt hk
  rw [he]
  constructor
  · apply sum_nonneg
    intro i hi
    have hl := lt_of_lt_of_le (mem_range.mp hi) hj
    exact mul_nonneg (mul_pos hw (d_pos i)).le (entry_error hk hl R).1
  calc
    _ ≤ ∑ i ∈ range j, w k * h k * d i ^ 2 / ((R+1).factorial : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hl := lt_of_lt_of_le (mem_range.mp hi) hj
      have hb := mag_bound hk hl.le R
      rw [col_one hl] at hb
      exact (mul_le_mul_of_nonneg_left ((entry_error hk hl R).2.trans hb)
        (mul_pos hw (d_pos i)).le).trans (by ring_nf; exact le_rfl)
    _ < _ := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, ← mul_sum]
      exact mul_lt_mul_of_pos_right (wh_sum_small hk j hj) (by positivity)

end Lottes.Weight
