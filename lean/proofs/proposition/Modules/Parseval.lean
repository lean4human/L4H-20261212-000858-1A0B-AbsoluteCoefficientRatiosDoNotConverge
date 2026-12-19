import Peak

open Complex Polynomial MeasureTheory Set
open scoped Interval
namespace CoefficientRatio
noncomputable section

def z (t : ℝ) : ℂ := cexp ((t : ℂ)*I)

def value (p : ℝ[X]) (t : ℝ) : ℂ := p.eval₂ Complex.ofRealHom (z t)

lemma z_norm (t : ℝ) : ‖z t‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]

lemma z_pow (t : ℝ) (n : ℕ) : z t ^ n = cexp ((n : ℂ) * I * t) := by
  rw [z, ← Complex.exp_nat_mul]
  ring_nf

lemma integral_phase (i j : ℕ) :
    (∫ t in (0:ℝ)..2*Real.pi, cexp (((i:ℂ)-j)*I*t)) = if i=j then (2*Real.pi : ℂ) else 0 := by
  by_cases hij : i=j
  · subst j
    simp
  · rw [ite_eq_right hij, integral_exp_mul_complex]
    · have he : (((i:ℂ)-j)*I * ((2*Real.pi : ℝ) : ℂ)) =
          ((↑((i:ℤ)-(j:ℤ))) : ℂ) * (2*Real.pi*I) := by push_cast; ring
      rw [he]
      have hh := Complex.exp_int_mul_two_pi_mul_I ((i:ℤ)-(j:ℤ))
      rw [hh]
      simp
    · exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hij)) I_ne_zero

lemma integral_value_sq (p : ℝ[X]) {N : ℕ} (hN : p.natDegree < N) :
    (∫ t in (0:ℝ)..2*Real.pi, ‖value p t‖^2) = (2*Real.pi) * ∑ j ∈ Finset.range N, (p.coeff j)^2 := by
  classical
  have he (t : ℝ) : value p t = ∑ i ∈ Finset.range N, (p.coeff i : ℂ)*cexp ((i:ℂ)*I*t) := by
    unfold value
    rw [Polynomial.eval₂_eq_sum_range' _ hN]
    apply Finset.sum_congr rfl
    intro i _
    rw [z_pow]
    rfl
  have hconj (t : ℝ) : star (value p t) =
      ∑ j ∈ Finset.range N, (p.coeff j : ℂ)*cexp (-(j:ℂ)*I*t) := by
    rw [he, star_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul]
    change (starRingEnd ℂ) (cexp ((j:ℂ)*I*t)) * (starRingEnd ℂ) (p.coeff j : ℂ) = _
    rw [← Complex.exp_conj]
    simp
    ring_nf
  have he' (t : ℝ) : (‖value p t‖^2 : ℂ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (p.coeff i : ℂ)*(p.coeff j : ℂ)*cexp (((i:ℂ)-j)*I*t) := by
    rw [← Complex.mul_conj' (value p t)]
    change value p t * star (value p t) = _
    rw [hconj, he, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show (((i:ℂ)-j)*I*t) = (i:ℂ)*I*t + (-(j:ℂ)*I*t) by ring, Complex.exp_add]
    ring
  have hc : (∫ t in (0:ℝ)..2*Real.pi, (‖value p t‖^2 : ℂ)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (p.coeff i : ℂ)*(p.coeff j : ℂ)*(if i=j then (2*Real.pi:ℂ) else 0) := by
    simp_rw [he']
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_const_mul, integral_phase]
      · intro j _
        apply Continuous.intervalIntegrable
        fun_prop
    · intro i _
      apply Continuous.intervalIntegrable
      fun_prop
  simp_rw [← Complex.ofReal_pow] at hc
  rw [intervalIntegral.integral_ofReal] at hc
  have hf : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (p.coeff i : ℂ)*(p.coeff j : ℂ)*(if i=j then (2*Real.pi:ℂ) else 0)) =
      (2*Real.pi : ℂ) * ∑ j ∈ Finset.range N, (p.coeff j : ℂ)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      contradiction
  rw [hf] at hc
  exact_mod_cast hc


end
end CoefficientRatio
