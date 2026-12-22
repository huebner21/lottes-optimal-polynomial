import Lottes.ImpulseSpectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Lottes.Forcing
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Sharp propagation bounds for additive perturbations

An index i in a sum over range k refers to update i + 1. The perturbation
budget is prescribed separately for each step. The energy norm is the norm
of the given real inner product on E.
-/

noncomputable section

open Polynomial Finset Set
namespace Lottes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Module.End ℝ E} {k : ℕ}

def amplification (k : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range k, ((k : ℝ) - i) * b k (i+1) * a (i+1)

private theorem lag {i : ℕ} (hi : i ∈ range k) :
    ((k - 1 - i : ℕ) : ℝ) + 1 = (k : ℝ) - i := by
  have hh := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  ring

theorem amplification_nonneg (k : ℕ) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ amplification k a := by
  apply Finset.sum_nonneg
  intro i hi
  have he := b_pos (show i+1 ≤ k from mem_range.mp hi)
  rw [← lag hi]
  exact mul_nonneg (by positivity) (ha _)

/-- The norm bound for the actual vector update. -/
theorem perturbation_bound [FiniteDimensional ℝ E] (hk : 1 ≤ k) (hM : M.IsSymmetric)
    (hspec : ∀ x : ℝ, M.HasEigenvalue x → x ∈ Ioc (0 : ℝ) 1)
    (g u₀ : E) (d : ℕ → E) :
    ‖iterate k M g u₀ d k - iterate k M g u₀ 0 k‖ ≤
      amplification k (fun i => ‖d i‖) := by
  rw [forced_solution]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hb := b_pos (show i+1 ≤ k from mem_range.mp hi)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, ← lag hi, mul_comm _ (b k (i+1)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_norm_le hk hM hspec _ _) hb.le

private theorem unit_eigenvector (he : M.HasEigenvalue 1) :
    ∃ v : E, M.HasEigenvector 1 v ∧ ‖v‖ = 1 := by
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have hn := norm_pos_iff.mpr hx.2
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  refine ⟨‖x‖⁻¹ • x, ⟨?_, ?_⟩, hunit⟩
  · rw [Module.End.mem_eigenspace_iff, map_smul, Module.End.mem_eigenspace_iff.mp hx.1,
      one_smul, one_smul]
  · exact norm_pos_iff.mp (by rw [hunit]; norm_num)

/-- A single unit eigenvector with alternating signs realizes every prescribed
profile of perturbation norms. No dimensional assumption is needed here. -/
theorem perturbation_attained (k : ℕ) (he : M.HasEigenvalue 1)
    (g u₀ : E) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ d : ℕ → E, (∀ i, ‖d i‖ = a i) ∧
      ‖iterate k M g u₀ d k - iterate k M g u₀ 0 k‖ = amplification k a := by
  obtain ⟨v, hv, hn⟩ := unit_eigenvector he
  let d : ℕ → E := fun i => ((-1 : ℝ)^(k-i) * a i) • v
  refine ⟨d, ?_, ?_⟩
  · intro i
    simp only [d, norm_smul, hn, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (ha i), mul_one]
  · have hresp : iterate k M g u₀ d k - iterate k M g u₀ 0 k = amplification k a • v := by
      rw [forced_solution, amplification, sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      unfold d
      rw [map_smul, Module.End.aeval_apply_of_hasEigenvector hv, kernel_at_one, lag hi,
        show k - (i+1) = k - 1 - i by omega, smul_smul, smul_smul]
      rcases neg_one_pow_eq_or ℝ (k - 1 - i) with h|h <;> rw [h] <;> ring_nf
    rw [hresp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (amplification_nonneg k ha), hn, mul_one]

/-- Concavity of sine gives a convenient all-step lower bound. -/
theorem b_linear_lower (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) :
    (j : ℝ) ≤ k * b k j := by
  let r := (2 * (j : ℝ) + 1) * theta k
  have hc : r ≤ Real.pi / 2 := contactAngle_le (k := k) ⟨j, by omega⟩
  have hp : 0 < r := mul_pos (by positivity) (theta_pos k)
  have hlo : (2 * (j : ℝ) + 1) / (2 * (k : ℝ) + 1) ≤ b k j := by
    have hh := Real.mul_le_sin hp.le hc
    have he : 2 / Real.pi * r = (2 * (j : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
      unfold r theta
      have h := Real.pi_pos
      field_simp
    rw [he] at hh
    exact hh
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_trans _ (mul_le_mul_of_nonneg_left hlo hk'.le)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  linarith

private theorem sum_steps (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1) = k * ((k : ℝ)+1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem sum_weighted_steps (k : ℕ) :
    ∑ i ∈ range k, ((k : ℝ) - i) * ((i : ℝ) + 1) = k * ((k : ℝ)+1) * (k+2) / 6 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have he (i : ℕ) : ((n : ℝ) + 1 - i) * ((i : ℝ) + 1) =
        ((n : ℝ) - i) * ((i : ℝ) + 1) + ((i : ℝ) + 1) := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ih, sum_steps]
    ring

/-- Two explicit quadratic bounds when all perturbation norms are one. -/
theorem amplification_growth (hk : 1 ≤ k) :
    ((k : ℝ) + 1) * (k + 2) / 6 ≤ amplification k (fun _ => 1) ∧
      amplification k (fun _ => 1) ≤ k * ((k : ℝ) + 1) / 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · apply le_of_mul_le_mul_left _ hk'
    rw [show (k : ℝ) * (((k : ℝ) + 1) * (k + 2) / 6) =
      k * ((k : ℝ)+1) * (k+2) / 6 by ring, ← sum_weighted_steps, amplification, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hb := b_linear_lower hk (show i + 1 ≤ k from mem_range.mp hi)
    push_cast at hb
    have hh : 0 ≤ (k : ℝ) - i := by rw [← lag hi]; positivity
    linarith only [mul_le_mul_of_nonneg_left hb hh]
  · have hsum : ∑ i ∈ range k, ((k : ℝ) - i) = k * ((k : ℝ) + 1) / 2 := by
      have hh := sum_steps k
      rw [Finset.sum_add_distrib] at hh
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh ⊢
      linarith
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_one, ← lag hi]
    exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)

end Lottes
