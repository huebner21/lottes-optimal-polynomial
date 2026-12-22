import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

open Polynomial Set Filter
open scoped Topology
namespace Lottes

/-- The fourth-kind Chebyshev polynomials. -/
def W : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1 + 2 * X
  | n + 2 => 2 * X * W (n + 1) - W n

def theta (k : ℕ) : ℝ := Real.pi / (2 * (2 * (k : ℝ) + 1))
def w (k : ℕ) : ℝ := Real.sin (theta k)
def s (k : ℕ) : ℝ := 1 - w k ^ 2

def optimizer (k : ℕ) : Polynomial ℝ :=
  C (w k) * (W k).comp (1 - C (2 * w k ^ 2) - C (2 * s k) * X)

def node (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  (Real.sin ((2 * (i.val : ℝ) + 1) * theta k) ^ 2 - w k ^ 2) / s k

theorem optimizer_eval (k : ℕ) (x : ℝ) :
    (optimizer k).eval x = w k * (W k).eval (1 - 2 * (w k ^ 2 + s k * x)) := by
  simp only [optimizer, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X]
  rw [show 1 - 2 * w k ^ 2 - 2 * s k * x = 1 - 2 * (w k ^ 2 + s k * x) by ring]


/-- Multiplication by sin r avoids removable singularities at integer multiples of π. -/
theorem W_sin (j : ℕ) (r : ℝ) :
    Real.sin r * (W j).eval (Real.cos (2 * r)) =
      Real.sin ((2 * (j : ℝ) + 1) * r) := by
  have rec_sin (a : ℝ) :
      Real.sin (a + 2 * r) = 2 * Real.cos (2 * r) * Real.sin a - Real.sin (a - 2 * r) := by
    rw [Real.sin_add, Real.sin_sub]
    ring
  induction j using Nat.twoStepInduction with
  | zero => simp [W]
  | one =>
    rw [W, eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * r = r + 2 * r by push_cast; ring]
    rw [rec_sin, show r - 2 * r = -r by ring, Real.sin_neg]
    ring
  | more n h0 h1 =>
    rw [W, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X, mul_sub,
      mul_left_comm (Real.sin r) (2 * Real.cos (2 * r)), h1, h0]
    rw [show (2 * ((n + 2 : ℕ) : ℝ) + 1) * r =
      (2 * ((n + 1 : ℕ) : ℝ) + 1) * r + 2 * r by push_cast; ring]
    rw [rec_sin, show (2 * ((n + 1 : ℕ) : ℝ) + 1) * r - 2 * r =
      (2 * (n : ℝ) + 1) * r by push_cast; ring]

theorem W_degree (j : ℕ) : (W j).natDegree ≤ j := by
  have h : (2 * X : Polynomial ℝ).natDegree ≤ 1 := by
    simp
  induction j using Nat.twoStepInduction with
  | zero => simp [W]
  | one =>
    rw [W]
    exact (natDegree_add_le _ _).trans (max_le (by simp) h)
  | more n h0 h1 =>
    rw [W]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans ((Nat.add_le_add h h1).trans (by omega))
    · omega

variable {k : ℕ}

theorem optimizer_degree (_hk : 1 ≤ k) : (optimizer k).natDegree ≤ k := by
  unfold optimizer
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  have h : (1 - C (2 * w k ^ 2) - C (2 * s k) * X : Polynomial ℝ).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_sub_le _ _).trans (by simp only [natDegree_C, natDegree_one]; decide)
    · simpa only [natDegree_X] using natDegree_C_mul_le (2 * s k) X
  exact (Nat.mul_le_mul (W_degree k) h).trans (by simp)

theorem theta_pos (k : ℕ) : 0 < theta k := by
  unfold theta
  positivity

theorem theta_mul (k : ℕ) : (2 * (k : ℝ) + 1) * theta k = Real.pi / 2 := by
  unfold theta
  have h : 0 < 2 * (k : ℝ) + 1 := by positivity
  field_simp

theorem theta_lt (hk : 1 ≤ k) : theta k < Real.pi / 2 := by
  rw [← theta_mul k]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact lt_mul_of_one_lt_left (theta_pos k) (by linarith)

theorem w_pos (hk : 1 ≤ k) : 0 < w k := by
  exact Real.sin_pos_of_pos_of_lt_pi (theta_pos k) (by linarith [theta_lt hk, Real.pi_pos])

theorem s_eq_cos_sq (k : ℕ) : s k = Real.cos (theta k) ^ 2 := by
  unfold s w
  linarith [Real.sin_sq_add_cos_sq (theta k)]

theorem s_pos (hk : 1 ≤ k) : 0 < s k := by
  rw [s_eq_cos_sq]
  exact pow_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [theta_pos k, Real.pi_pos], theta_lt hk⟩) 2

theorem w_div_s_tan (_hk : 1 ≤ k) : w k ^ 2 / s k = Real.tan (theta k) ^ 2 := by
  rw [s_eq_cos_sq, Real.tan_eq_sin_div_cos, div_pow]
  rfl

theorem optimizer_sin (k : ℕ) {x r : ℝ} (hr : w k ^ 2 + s k * x = Real.sin r ^ 2) :
    Real.sin r * (optimizer k).eval x = w k * Real.sin ((2 * (k : ℝ) + 1) * r) := by
  rw [optimizer_eval, hr, ← Real.cos_two_mul_eq_one_sub,
    mul_left_comm (Real.sin r) (w k), W_sin]

theorem optimizer_zero (hk : 1 ≤ k) : (optimizer k).eval 0 = 1 := by
  apply mul_left_cancel₀ (w_pos hk).ne'
  have hr : w k ^ 2 + s k * 0 = Real.sin (theta k) ^ 2 := by simp [w]
  exact (optimizer_sin k hr).trans (by rw [theta_mul, Real.sin_pi_div_two])


/-- The transformation also works to the left of zero. This extension makes
the equality at zero an interior maximum for the weighted square. -/
theorem optimizer_bound_extended (k : ℕ) {x : ℝ}
    (hx : w k ^ 2 + s k * x ∈ Icc (0 : ℝ) 1) :
    (w k ^ 2 + s k * x) * ((optimizer k).eval x) ^ 2 ≤ w k ^ 2 := by
  let y := w k ^ 2 + s k * x
  let r := Real.arcsin (Real.sqrt y)
  have hr : w k ^ 2 + s k * x = Real.sin r ^ 2 := by
    have hu : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hx.2
    have hl : -1 ≤ Real.sqrt y := by linarith [Real.sqrt_nonneg y]
    rw [show r = Real.arcsin (Real.sqrt y) by rfl, Real.sin_arcsin hl hu,
      Real.sq_sqrt (show 0 ≤ y from hx.1)]
  rw [hr, ← mul_pow, optimizer_sin k hr, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)

theorem optimizer_bound (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (w k ^ 2 + s k * x) * ((optimizer k).eval x) ^ 2 ≤ w k ^ 2 := by
  apply optimizer_bound_extended
  refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg (s_pos hk).le hx.1), ?_⟩
  have h := mul_le_of_le_one_right (s_pos hk).le hx.2
  exact (add_le_add_right h _).trans (by unfold s; linarith)

theorem optimizer_derivative (hk : 1 ≤ k) :
    (optimizer k).derivative.eval 0 = -s k / (2 * w k ^ 2) := by
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul (s k)).const_add (w k ^ 2))
  have hzero : (w k ^ 2 + s k * 0) ∈ Ioo (0 : ℝ) 1 := by
    have h := s_pos hk
    unfold s at h
    simpa using (show w k ^ 2 ∈ Ioo (0 : ℝ) 1 from
      ⟨pow_pos (w_pos hk) 2, by linarith⟩)
  have hmax : IsLocalMax
      (fun x : ℝ => (w k ^ 2 + s k * x) * ((optimizer k).eval x) ^ 2) 0 := by
    have hh := hd.continuousAt.eventually_mem (Ioo_mem_nhds hzero.1 hzero.2)
    apply hh.mono
    intro x hx
    simpa only [optimizer_zero hk, mul_zero, add_zero, one_pow, mul_one]
      using optimizer_bound_extended k (x := x) ⟨hx.1.le, hx.2.le⟩
  have he := hmax.hasDerivAt_eq_zero
    (hd.fun_mul (((optimizer k).hasDerivAt 0).fun_pow 2))
  norm_num [optimizer_zero hk] at he
  rw [eq_div_iff (mul_pos (by norm_num) (pow_pos (w_pos hk) 2)).ne']
  linarith


/-- The antinodes in the half-angle parameter. -/
def contactAngle (k : ℕ) (i : Fin (k + 1)) : ℝ := (2 * (i.val : ℝ) + 1) * theta k

theorem contactAngle_pos (i : Fin (k + 1)) : 0 < contactAngle k i :=
  mul_pos (by positivity) (theta_pos k)

theorem contactAngle_strict (k : ℕ) : StrictMono (contactAngle k) := by
  intro i j hij
  have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
  exact mul_lt_mul_of_pos_right (by linarith) (theta_pos k)

theorem contactAngle_last (k : ℕ) : contactAngle k (Fin.last k) = Real.pi / 2 :=
  theta_mul k

theorem contactAngle_le (i : Fin (k + 1)) : contactAngle k i ≤ Real.pi / 2 :=
  ((contactAngle_strict k).monotone (Fin.le_last i)).trans_eq (contactAngle_last k)

theorem contactAngle_sin_pos (i : Fin (k + 1)) : 0 < Real.sin (contactAngle k i) :=
  Real.sin_pos_of_pos_of_lt_pi (contactAngle_pos i)
    (by linarith [contactAngle_le i, Real.pi_pos])

theorem node_zero (_hk : 1 ≤ k) : node k 0 = 0 := by
  simp [node, w]

theorem node_last (hk : 1 ≤ k) : node k (Fin.last k) = 1 := by
  change (Real.sin (contactAngle k (Fin.last k)) ^ 2 - w k ^ 2) / s k = 1
  rw [contactAngle_last, Real.sin_pi_div_two, one_pow]
  exact div_self (s_pos hk).ne'

theorem node_strict (hk : 1 ≤ k) : StrictMono (node k) := by
  intro i j hij
  have h : Real.sin (contactAngle k i) < Real.sin (contactAngle k j) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [contactAngle_pos i, Real.pi_pos]) (contactAngle_le j)
      (contactAngle_strict k hij)
  apply div_lt_div_of_pos_right _ (s_pos hk)
  exact sub_lt_sub_right ((sq_lt_sq₀ (contactAngle_sin_pos i).le
    (contactAngle_sin_pos j).le).mpr h) _

theorem node_mem (hk : 1 ≤ k) (i : Fin (k + 1)) : node k i ∈ Icc (0 : ℝ) 1 :=
  ⟨(node_zero hk).symm.trans_le ((node_strict hk).monotone (Fin.zero_le i)),
    ((node_strict hk).monotone (Fin.le_last i)).trans_eq (node_last hk)⟩

theorem node_arg (hk : 1 ≤ k) (i : Fin (k + 1)) :
    w k ^ 2 + s k * node k i = Real.sin (contactAngle k i) ^ 2 := by
  unfold node contactAngle
  rw [mul_div_cancel₀ _ (s_pos hk).ne']
  ring

theorem node_value (hk : 1 ≤ k) (i : Fin (k + 1)) :
    Real.sin (contactAngle k i) * (optimizer k).eval (node k i) =
      w k * (-1 : ℝ) ^ i.val := by
  have ha : (2 * (k : ℝ) + 1) * contactAngle k i = Real.pi / 2 + (i.val : ℝ) * Real.pi := by
    unfold contactAngle
    rw [mul_left_comm, theta_mul]
    ring
  rw [optimizer_sin k (node_arg hk i), ha, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

theorem node_contact (hk : 1 ≤ k) (i : Fin (k + 1)) :
    (w k ^ 2 + s k * node k i) * ((optimizer k).eval (node k i)) ^ 2 = w k ^ 2 := by
  rw [node_arg hk, ← mul_pow, node_value hk, mul_pow, pow_right_comm (-1 : ℝ),
    neg_one_sq, one_pow, mul_one]

theorem node_sign (hk : 1 ≤ k) (i : Fin (k + 1)) :
    0 < (-1 : ℝ) ^ i.val * (optimizer k).eval (node k i) := by
  apply pos_of_mul_pos_right _ (contactAngle_sin_pos i).le
  rw [mul_left_comm, node_value hk, mul_left_comm, ← sq, pow_right_comm (-1 : ℝ),
    neg_one_sq, one_pow, mul_one]
  exact w_pos hk

end Lottes
