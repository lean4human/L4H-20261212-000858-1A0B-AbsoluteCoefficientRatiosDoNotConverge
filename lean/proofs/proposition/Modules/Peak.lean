import Mathlib

open Complex
namespace CoefficientRatio
noncomputable section

def f (t : ℝ) : ℂ := 1 + cexp ((t : ℂ) * I) - cexp ((t : ℂ) * I) ^ 3

def c₀ : ℝ := (Real.sqrt 13 - 1) / 6

def M : ℝ := Real.sqrt ((97 + 26 * Real.sqrt 13) / 27)

lemma c₀_eq : 3*c₀^2+c₀-1=0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  unfold c₀
  nlinarith

lemma c₀_bounds : (0 : ℝ) < c₀ ∧ c₀ < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have hp : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  unfold c₀
  constructor <;> nlinarith

lemma M_pos : 0 < M := by unfold M; positivity

lemma norm_f_sq (t : ℝ) :
    ‖f t‖ ^ 2 = 5+8*Real.cos t-4*(Real.cos t)^2-8*(Real.cos t)^3 := by
  unfold f
  rw [Complex.sq_norm, ← Complex.exp_nat_mul]
  have h₁ : cexp ((t : ℂ) * I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
    rw [← Complex.cos_add_sin_I]
    simp
  have h₃ : cexp ((3 : ℕ) * ((t : ℂ) * I)) =
      (Real.cos (3*t) : ℂ) + (Real.sin (3*t) : ℂ) * I := by
    rw [show (3 : ℕ) * ((t : ℂ) * I) = ((3*t : ℝ) : ℂ) * I by push_cast; ring]
    rw [← Complex.cos_add_sin_I]
    simp
  rw [h₁,h₃]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im]
  rw [Real.cos_three_mul,Real.sin_three_mul]
  have h := Real.sin_sq_add_cos_sq t
  linear_combination (16*(Real.sin t)^4 - 16*(Real.cos t)^2*(Real.sin t)^2 + 16*(Real.cos t)^4 - 16*(Real.cos t)^2 + 4) * h

lemma peak_factor (c : ℝ) :
    M^2 - (5+8*c-4*c^2-8*c^3) = 4*(c-c₀)^2*(2*c+1+4*c₀) := by
  have h := c₀_eq
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (97+26*Real.sqrt 13)/27)
  have hM : M^2 = (97+26*Real.sqrt 13)/27 := hs
  rw [hM]
  have hc : Real.sqrt 13 = 6*c₀+1 := by unfold c₀; ring
  rw [hc]
  linear_combination (8*c+(-16/3:ℝ)*c₀+4/9) * h

lemma peak_factor_positive (c : ℝ) (hc : -1 ≤ c) :
    0 < 2*c+1+4*c₀ := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have hp : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  unfold c₀
  nlinarith

lemma norm_f_le (t : ℝ) : ‖f t‖ ≤ M := by
  have h := peak_factor (Real.cos t)
  rw [← norm_f_sq] at h
  have hnonneg : 0 ≤ 4*(Real.cos t-c₀)^2*(2*Real.cos t+1+4*c₀) := by
    apply mul_nonneg (by positivity)
    exact (peak_factor_positive (Real.cos t) (Real.neg_one_le_cos t)).le
  nlinarith [norm_nonneg (f t), M_pos]

lemma norm_f_eq_iff (t : ℝ) : ‖f t‖ = M ↔ Real.cos t = c₀ := by
  have h := peak_factor (Real.cos t)
  rw [← norm_f_sq] at h
  have hpos := peak_factor_positive (Real.cos t) (Real.neg_one_le_cos t)
  constructor
  · intro he
    rw [he,sub_self] at h
    have hh : (Real.cos t-c₀)^2 = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hpos.ne')).resolve_left (by norm_num)
    nlinarith
  · intro he
    rw [he,sub_self,zero_pow (by norm_num),mul_zero,zero_mul] at h
    nlinarith [norm_nonneg (f t),M_pos]

end
end CoefficientRatio
