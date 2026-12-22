import Lottes.Optimizer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The tangent half-angle representation

The predicate Trig m f expresses the rational degree bound after any rotation.
It contains the usual real trigonometric polynomials of degree at most m,
as seen by closure under addition, multiplication and frequency shifts.
-/

noncomputable section

open Real Polynomial
namespace Lottes.Riesz

def angle (δ z : ℝ) : ℝ := δ + 2 * arctan z

def Trig (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, ∃ p : ℝ[X], p.natDegree ≤ 2*m ∧
    ∀ z : ℝ, p.eval z = (1 + z^2)^m * f (angle δ z)

variable {m n : ℕ} {f g : ℝ → ℝ}

theorem Trig.const (n : ℕ) (c : ℝ) : Trig n (fun _ => c) := by
  intro δ
  refine ⟨(1 + X^2)^n * C c, ?_, ?_⟩
  · apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero, natDegree_pow, mul_comm 2 n]
    apply Nat.mul_le_mul_left
    exact (natDegree_add_le _ _).trans (by simp [natDegree_pow])
  · intro z
    simp

theorem Trig.add (hf : Trig n f) (hg : Trig n g) : Trig n (fun t => f t + g t) := by
  intro δ
  obtain ⟨p,hp,he⟩ := hf δ
  obtain ⟨q,hq,hu⟩ := hg δ
  refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), ?_⟩
  intro z
  rw [eval_add, he, hu, mul_add]

theorem Trig.sub (hf : Trig n f) (hg : Trig n g) : Trig n (fun t => f t - g t) := by
  intro δ
  obtain ⟨p,hp,he⟩ := hf δ
  obtain ⟨q,hq,hu⟩ := hg δ
  refine ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), ?_⟩
  intro z
  rw [eval_sub, he, hu, mul_sub]

theorem Trig.mul (hf : Trig n f) (hg : Trig m g) : Trig (n+m) (fun t => f t * g t) := by
  intro δ
  obtain ⟨p,hp,he⟩ := hf δ
  obtain ⟨q,hq,hu⟩ := hg δ
  refine ⟨p*q, natDegree_mul_le.trans ((Nat.add_le_add hp hq).trans (by omega)), ?_⟩
  intro z
  rw [eval_mul, he, hu, pow_add]
  ring

theorem Trig.scale (hf : Trig n f) (c : ℝ) : Trig n (fun t => c * f t) := by
  simpa only [zero_add] using (Trig.const 0 c).mul hf

theorem Trig.mono (hf : Trig n f) (h : n ≤ m) : Trig m f := by
  simpa only [mul_one, Nat.add_sub_of_le h] using hf.mul (Trig.const (m-n) 1)

theorem Trig.shift (hf : Trig n f) (a : ℝ) : Trig n (fun t => f (a + t)) := by
  intro δ
  simpa only [angle, add_assoc] using hf (a + δ)

theorem Trig.pow (hf : Trig n f) (m : ℕ) : Trig (n*m) (fun t => (f t)^m) := by
  induction m with
  | zero => simpa only [mul_zero, pow_zero] using Trig.const 0 1
  | succ m ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hf

theorem Trig.poly (hf : Trig n f) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    Trig (n*m) (fun t => p.eval (f t)) := by
  have H (j : ℕ) (hj : j ≤ m+1) :
      Trig (n*m) (fun t => ∑ i ∈ Finset.range j, p.coeff i * f t ^ i) := by
    induction j with
    | zero => simpa using Trig.const (n*m) 0
    | succ j ih =>
      simp only [Finset.sum_range_succ]
      exact (ih (by omega)).add (((hf.pow j).scale (p.coeff j)).mono
        (Nat.mul_le_mul_left _ (by omega)))
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact H _ le_rfl

private theorem double_angle (z : ℝ) :
    (1+z^2) * sin (2 * arctan z) = 2*z ∧ (1+z^2) * cos (2 * arctan z) = 1-z^2 := by
  have h : 0 < 1+z^2 := by positivity
  have hs := Real.sq_sqrt h.le
  rw [sin_two_mul, cos_two_mul, sin_arctan, cos_arctan]
  constructor <;> field_simp <;> rw [hs]
  ring

theorem trig_sin : Trig 1 Real.sin := by
  intro δ
  refine ⟨C (sin δ) * (1 - X^2) + C (2 * cos δ) * X, ?_, ?_⟩
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp [natDegree_pow]))
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro z
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, pow_one, angle,
      sin_add]
    obtain ⟨ha,hb⟩ := double_angle z
    linarith only [congrArg (fun y : ℝ => y * cos δ) ha, congrArg (fun y : ℝ => y * sin δ) hb]

theorem trig_cos : Trig 1 Real.cos := by
  have he : Real.cos = fun t => Real.sin (π/2 + t) := by
    ext t
    rw [add_comm, sin_add_pi_div_two]
  rw [he]
  exact trig_sin.shift _

theorem trig_harmonics (m : ℕ) :
    Trig m (fun t => cos (m*t)) ∧ Trig m (fun t => sin (m*t)) := by
  induction m with
  | zero => simpa using And.intro (Trig.const 0 1) (Trig.const 0 0)
  | succ m ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, cos_add, sin_add]
    exact ⟨(ih.1.mul trig_cos).sub (ih.2.mul trig_sin), (ih.2.mul trig_cos).add (ih.1.mul trig_sin)⟩

end Lottes.Riesz
