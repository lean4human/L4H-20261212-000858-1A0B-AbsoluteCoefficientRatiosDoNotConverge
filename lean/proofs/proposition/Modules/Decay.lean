import Parseval

open Complex Polynomial Filter MeasureTheory
open scoped Topology Interval

namespace CoefficientRatio
noncomputable section

def P : ℝ[X] := C M⁻¹ * (1+X-X^3)

def q : ℝ[X] := X^2-C (2*c₀)*X+1

def rho (t : ℝ) : ℝ := ‖f t‖^2/M^2

lemma rho_nonneg (t : ℝ) : 0 ≤ rho t := by unfold rho; positivity

lemma rho_le_one (t : ℝ) : rho t ≤ 1 := by
  unfold rho
  apply div_le_one_of_le₀
  · have h := norm_f_le t
    nlinarith [M_pos,norm_nonneg (f t)]
  · positivity

lemma norm_value_P (t : ℝ) : ‖value P t‖^2 = rho t := by
  have he : value P t = (M⁻¹ : ℂ) * f t := by
    simp [value,P,z,f,Complex.ofRealHom]
  rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg M_pos.le,mul_pow,inv_pow]
  unfold rho
  ring

lemma norm_value_q (t : ℝ) : ‖value q t‖^2 = 4*(Real.cos t-c₀)^2 := by
  have he : value q t = z t * (2*(Real.cos t-c₀) : ℝ) := by
    have hz : z t = (Real.cos t:ℂ)+(Real.sin t:ℂ)*I := by
      unfold z
      rw [← Complex.cos_add_sin_I]
      simp
    simp only [value,q,eval₂_add,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,eval₂_one,
      hz]
    change (↑(Real.cos t) + ↑(Real.sin t) * I)^2 - ↑(2*c₀)*(↑(Real.cos t) + ↑(Real.sin t)*I)+1 = _
    apply Complex.ext
    · simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re]
      nlinarith [Real.sin_sq_add_cos_sq t]
    · simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_im]
      ring
  rw [he,norm_mul,z_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

def Cbound : ℝ := M^2/(4*c₀-1)

lemma denom_pos : 0 < 4*c₀-1 := by
  have h := peak_factor_positive (-1) le_rfl
  linarith

lemma Cbound_pos : 0 < Cbound := by unfold Cbound; positivity [denom_pos,M_pos]

lemma norm_q_le (t : ℝ) : ‖value q t‖^2 ≤ Cbound*(1-rho t) := by
  rw [norm_value_q]
  unfold Cbound rho
  have hM : M^2 ≠ 0 := pow_ne_zero _ M_pos.ne'
  rw [show M^2/(4*c₀-1)*(1-‖f t‖^2/M^2) =
      (M^2-‖f t‖^2)/(4*c₀-1) by field_simp [denom_pos.ne',M_pos.ne'] ]
  rw [le_div_iff₀ denom_pos, norm_f_sq, peak_factor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.neg_one_le_cos t]

lemma geometric_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    (n : ℝ)*(1-r)*r^n ≤ 1 := by
  have hn : (n : ℝ)*r^n ≤ ∑ i ∈ Finset.range n, r^i := by
    calc
      _ = ∑ _i ∈ Finset.range n, r^n := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hr hr' (Finset.mem_range.mp hi).le
  have hs := geom_sum_mul_neg r n
  calc
    _ = ((n : ℝ)*r^n)*(1-r) := by ring
    _ ≤ (∑ i ∈ Finset.range n, r^i)*(1-r) := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hr')
    _ = 1-r^n := hs
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr _)

lemma integrand_bound (n : ℕ) (t : ℝ) :
    ‖(n : ℝ)*‖value (q*P^n) t‖^2‖ ≤ Cbound := by
  have he : ‖value (q*P^n) t‖^2 = ‖value q t‖^2 * rho t ^ n := by
    simp only [value,eval₂_mul,eval₂_pow,norm_mul,norm_pow,mul_pow,← pow_mul]
    rw [Nat.mul_comm n 2,pow_mul]
    change ‖value q t‖^2 * (‖value P t‖^2)^n = _
    rw [norm_value_P]
    rfl
  rw [he,Real.norm_of_nonneg (by positivity [rho_nonneg t])]
  calc
    _ ≤ (n : ℝ) * (Cbound*(1-rho t)*rho t^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_q_le t) (by positivity [rho_nonneg t])) (by positivity)
    _ = Cbound*((n : ℝ)*(1-rho t)*rho t^n) := by ring
    _ ≤ Cbound := by
      simpa using mul_le_mul_of_nonneg_left (geometric_bound (rho_nonneg t) (rho_le_one t) n) Cbound_pos.le

lemma value_continuous (p : ℝ[X]) : Continuous (value p) := by
  unfold value z
  simp_rw [← Polynomial.eval_map]
  fun_prop

lemma integrand_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)*‖value (q*P^n) t‖^2) atTop (𝓝 0) := by
  have he (n : ℕ) : ‖value (q*P^n) t‖^2 = ‖value q t‖^2 * rho t ^ n := by
    simp only [value,eval₂_mul,eval₂_pow,norm_mul,norm_pow,mul_pow,← pow_mul]
    rw [Nat.mul_comm n 2,pow_mul]
    change ‖value q t‖^2 * (‖value P t‖^2)^n = _
    rw [norm_value_P]
    rfl
  by_cases h : rho t = 1
  · have hz : ‖value q t‖^2 = 0 := by
      have hh := norm_q_le t
      rw [h,sub_self,mul_zero] at hh
      exact le_antisymm hh (by positivity)
    simp only [he,hz,zero_mul,mul_zero]
    exact tendsto_const_nhds
  · have ht := tendsto_self_mul_const_pow_of_lt_one (rho_nonneg t)
      (lt_of_le_of_ne (rho_le_one t) h)
    have hf := (tendsto_const_nhds (x := ‖value q t‖^2)).mul ht
    rw [mul_zero] at hf
    apply hf.congr
    intro n
    rw [he]
    ring

lemma integral_decay :
    Tendsto (fun n : ℕ => (n : ℝ)*(∫ t in (0:ℝ)..2*Real.pi, ‖value (q*P^n) t‖^2))
      atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume) (a := (0:ℝ)) (b := 2*Real.pi)
    (F := fun n : ℕ => fun t => (n : ℝ)*‖value (q*P^n) t‖^2)
    (f := fun _ => 0) (fun _ => Cbound)
    (Eventually.of_forall (fun n => ((value_continuous (q*P^n)).norm.pow 2 |>.const_mul _).aestronglyMeasurable))
    (Eventually.of_forall (fun n => ae_of_all _ (fun t _ => integrand_bound n t)))
    (continuous_const.intervalIntegrable _ _)
    (ae_of_all _ (fun t _ => integrand_tendsto t))
  simpa only [intervalIntegral.integral_const_mul,intervalIntegral.integral_zero] using h

end
end CoefficientRatio
