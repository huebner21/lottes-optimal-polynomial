import Lottes.Weights

/-! # Fourier recovery of the ordinary fourth-kind increments

Both identities follow by summation by parts with the same tail sums.
The cosine difference identity is polynomial and holds also at t = 0.
-/

noncomputable section

open Polynomial Finset Real
namespace Lottes.Weight

variable {k j : ℕ}

/-- The coefficient of the j-th exponential in the symmetric Laurent expansion. -/
def q (k j : ℕ) : ℝ := ∑ i ∈ Ico j (k+1), w k * entry k i

theorem q_tail (k j : ℕ) :
    q k j = ∑ i ∈ Ico j (k+1), a k i / (2 * (i : ℝ) + 1) := by
  apply sum_congr rfl
  intro i _
  change w k * entry k i = w k * d i * entry k i / d i
  have hd := d_pos i
  field_simp

theorem q_step (hj : j ≤ k) :
    q k j = w k * entry k j + q k (j+1) :=
  Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hj) _

private theorem weighted_tail (f g : ℕ → ℝ) (hg : ∀ i, g (i+1) = f (i+1) - f i)
    (hj : j ≤ k) :
    ∑ i ∈ Ico j (k+1), w k * entry k i * f i =
      q k j * f j + ∑ i ∈ Ico (j+1) (k+1), q k i * g i := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_self k), q_step le_rfl]
    simp [q]
  | of_succ n hn ih =>
    rw [sum_eq_sum_Ico_succ_bot (show n < k+1 by omega), ih, q_step (show n ≤ k by omega),
      sum_eq_sum_Ico_succ_bot (show n+1 < k+1 by omega), hg]
    ring

theorem W_cos_step (j : ℕ) (t : ℝ) :
    (W (j+1)).eval (cos t) - (W j).eval (cos t) = 2 * cos (((j : ℝ)+1) * t) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [W]
  | one =>
    simp only [W, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, eval_sub, Nat.cast_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, cos_two_mul]
    ring
  | more n h0 h1 =>
    let u := ((n : ℝ) + 1 + 1) * t
    have hc : cos (u + t) = 2 * cos t * cos u - cos (u - t) := by
      rw [cos_add, cos_sub]
      ring
    rw [show u - t = ((n : ℝ) + 1)*t by unfold u; ring] at hc
    rw [show (((n + 2 : ℕ) : ℝ) + 1) * t = u + t by unfold u; push_cast; ring, hc]
    have ha := congrArg (eval (cos t)) (show W (n+2) = 2*X*W (n+1) - W n from W.eq_3 n)
    have hb := congrArg (eval (cos t)) (show W (n+2+1) = 2*X*W (n+2) - W (n+1) from W.eq_3 (n+1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at ha hb
    push_cast at h1
    unfold u
    linarith only [ha, hb, h0, congrArg (fun y : ℝ => 2 * cos t * y) h1]

/-- The optimizer has the indicated finite cosine expansion for every real angle. -/
theorem fourier_expansion (hk : 0 < k) (t : ℝ) :
    (optimizer k).eval ((1 - cos t) / 2) =
      q k 0 + 2 * ∑ i ∈ Ico 1 (k+1), q k i * cos ((i : ℝ) * t) := by
  have hi (i : ℕ) : 2 * cos (((i+1 : ℕ) : ℝ) * t) =
      (W (i+1)).eval (cos t) - (W i).eval (cos t) := by
    push_cast
    exact (W_cos_step i t).symm
  have hh := weighted_tail (fun i => (W i).eval (cos t))
    (fun i => 2 * cos ((i : ℝ) * t)) hi (Nat.zero_le k)
  rw [optimizer_expansion hk, show 1 - 2 * ((1 - cos t) / 2) = cos t by ring]
  simp only [Nat.Ico_zero_eq_range, W, eval_one, mul_one] at hh
  rw [hh, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Recover each implementation weight directly from the Fourier coefficients. -/
theorem beta_fourier (hk : 0 < k) (hj : j ≤ k) :
    beta k j = (2 * (j : ℝ) + 1) * q k j + 2 * ∑ i ∈ Ico (j+1) (k+1), q k i := by
  have h := weighted_tail d (fun _ => 2) (fun i => by unfold d; push_cast; ring) hj
  have hb : beta k j = ∑ i ∈ Ico j (k+1), w k * entry k i * d i := by
    rw [beta, ← a_sum hk, ← sum_Ico_eq_sub _ (show j ≤ k+1 by omega)]
    apply sum_congr rfl
    intro i _
    unfold a
    ring
  rw [hb, h, ← Finset.sum_mul, mul_comm (q k j), mul_comm _ (2 : ℝ)]
  rfl

end Lottes.Weight
