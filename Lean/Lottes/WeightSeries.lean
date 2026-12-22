import Lottes.WeightParams

/-! # The matrix exponential column and its alternating remainder -/

noncomputable section
namespace Lottes.Weight
open Finset Filter Topology

variable {k i : ℕ}

def v (k r i : ℕ) : ℝ := ((-h k)^r / (r.factorial : ℝ)) * col k r i

theorem v_zero (k i : ℕ) : v k 0 i = if i = k then 1 else 0 := by
  simp [v, col]

theorem v_succ (k r i : ℕ) :
    v k (r+1) i = (-h k / ((r : ℝ) + 1)) * applyM k (v k r) i := by
  change _ = _ * applyM k (fun j => ((-h k)^r / (r.factorial : ℝ)) * col k r j) i
  rw [applyM_scale, v, col, Nat.factorial_succ, pow_succ]
  push_cast
  rw [div_mul_eq_div_div]
  ring

/-- Unsigned terms with the constant term excluded. -/
def mag (k i r : ℕ) : ℝ :=
  (h k ^ (r+1) * col k (r+1) i) / ((r+1).factorial : ℝ)

theorem mag_zero (hi : i < k) : mag k i 0 = h k * d i := by
  simp [mag, col_one hi]

theorem v_mag (k i r : ℕ) : v k (r+1) i = -((-1 : ℝ)^r * mag k i r) := by
  unfold v mag
  rw [neg_pow, pow_succ (-1 : ℝ)]; ring

theorem mag_ge (hk : 0 < k) (i r : ℕ) : 0 ≤ mag k i r := by
  unfold mag
  exact div_nonneg (mul_nonneg (pow_nonneg (h_gt hk).le _) (col_nonneg _ _ _)) (by positivity)

theorem num_le (hk : 0 < k) (hi : i ≤ k) (r : ℕ) :
    h k ^ (r+2) * col k (r+2) i ≤ h k ^ (r+1) * col k (r+1) i := by
  have hh := h_gt hk
  calc
    _ ≤ h k ^ (r+2) * (K k * col k (r+1) i) :=
      mul_le_mul_of_nonneg_left (col_succ_le hi r) (by positivity)
    _ = h k * K k * (h k ^ (r+1) * col k (r+1) i) := by ring
    _ ≤ _ := mul_le_of_le_one_left
      (mul_nonneg (by positivity) (col_nonneg _ _ _)) (hK_small hk).le

theorem mag_step (hk : 0 < k) (hi : i ≤ k) (r : ℕ) :
    ((r : ℝ) + 2) * mag k i (r+1) ≤ mag k i r := by
  unfold mag
  rw [Nat.factorial_succ (r+1)]
  push_cast
  rw [show (r : ℝ) + 1 + 1 = r + 2 by ring]
  have hr : (0 : ℝ) < r + 2 := by positivity
  rw [← mul_div_assoc, mul_div_mul_left _ _ hr.ne']
  exact div_le_div_of_nonneg_right (num_le hk hi r) (by positivity)

theorem mag_anti (hk : 0 < k) (hi : i ≤ k) : Antitone (mag k i) := by
  apply antitone_nat_of_succ_le
  intro r
  exact (le_mul_of_one_le_left (mag_ge hk _ _) (by linarith [Nat.cast_nonneg (α := ℝ) r] :
    1 ≤ (r : ℝ) + 2)).trans (mag_step hk hi r)

theorem mag_bound (hk : 0 < k) (hi : i ≤ k) (R : ℕ) :
    mag k i R ≤ h k * col k 1 i / ((R+1).factorial : ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  induction R with
  | zero => simp
  | succ r ih => exact (num_le hk hi r).trans ih

def entry (k i : ℕ) : ℝ := ∑' r : ℕ, v k r i

theorem v_hasSum (hk : 0 < k) (hi : i ≤ k) :
    HasSum (fun r => v k r i) (entry k i) := by
  apply Summable.hasSum
  rw [← summable_nat_add_iff 1]
  have hs := (summable_nat_add_iff 1).mpr
    (NormedSpace.expSeries_div_summable (1 : ℝ))
  apply Summable.of_norm_bounded (hs.mul_left (h k * col k 1 i))
  intro r
  rw [v_mag, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (mag_ge hk _ _)]
  simpa only [one_pow, ← mul_div_assoc, mul_one] using mag_bound hk hi r

def tail (k i R : ℕ) := ∑ r ∈ range R, v k (r+1) i

theorem entry_error (hk : 0 < k) (hi : i < k) (R : ℕ) :
    0 ≤ (-1 : ℝ)^R * (tail k i R - entry k i) ∧
    (-1 : ℝ)^R * (tail k i R - entry k i) ≤ mag k i R := by
  have hs := (hasSum_nat_add_iff' 1).mpr (v_hasSum hk hi.le)
  have hc : HasSum (fun r => (-1 : ℝ)^r * mag k i r) (-entry k i) := by
    simpa only [v_mag, sum_range_one, v_zero, if_neg hi.ne, sub_zero, neg_neg] using hs.neg
  have he := (mag_anti hk hi.le).alternating_series_le_tendsto hc.tendsto_sum_nat
  have ho := (mag_anti hk hi.le).tendsto_le_alternating_series hc.tendsto_sum_nat
  have ht (r : ℕ) : tail k i r = -(∑ n ∈ range r, (-1 : ℝ)^n * mag k i n) := by
    simp [tail, v_mag, sum_neg_distrib]
  rw [ht]
  rcases Nat.even_or_odd R with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, ← two_mul]
    have h1 := he r
    have h2 := ho r
    rw [sum_range_succ] at h2
    simp only [show (-1 : ℝ) ^ (2*r) = 1 by simp, one_mul] at *
    constructor <;> linarith
  · rw [hr]
    have h1 := ho r
    have h2 := he (r+1)
    rw [show 2 * (r+1) = 2*r+1+1 by ring, sum_range_succ] at h2
    simp only [pow_succ (-1 : ℝ), show (-1 : ℝ) ^ (2*r) = 1 by simp, one_mul, neg_one_mul] at *
    constructor <;> linarith

theorem entry_bounds (hk : 0 < k) (hi : i < k) :
    -(h k * d i) ≤ entry k i ∧ entry k i < 0 := by
  have he := (entry_error hk hi 0).2
  have he' := (entry_error hk hi 2).1
  have hp := mag_step hk hi.le 0
  have hpos := mul_pos (h_gt hk) (d_pos i)
  norm_num [tail, sum_range_succ, v_mag, mag_zero hi] at he he' hp
  constructor <;> linarith

theorem entry_top (hk : 0 < k) : entry k k = s k ^ k := by
  have H := NormedSpace.expSeries_div_hasSum_exp ((k:ℝ) * (-h k))
  rw [← Real.exp_eq_exp_ℝ, Real.exp_nat_mul, h, neg_neg, Real.exp_log (s_gt hk)] at H
  exact (v_hasSum hk le_rfl).unique (H.congr_fun (fun r => by
    simp only [v, col_top, h, neg_neg, mul_pow]
    ring))

end Lottes.Weight
