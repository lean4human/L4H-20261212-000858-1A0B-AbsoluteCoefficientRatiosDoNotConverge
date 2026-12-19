import Peak

open Complex Polynomial
namespace CoefficientRatio
noncomputable section
lemma irrational_twice_c₀ : Irrational (2*c₀) := by
  have h : Irrational (Real.sqrt 13) := by
    exact (show Nat.Prime 13 by decide).irrational_sqrt
  unfold c₀
  intro he
  obtain ⟨q,hq⟩ := he
  apply h
  refine ⟨3*q+1,?_⟩
  push_cast
  linarith

lemma not_integral_twice_c₀ : ¬ IsIntegral ℤ (2*c₀) := by
  intro hi
  let p : Polynomial ℚ := X^2 + C (2/3) * X - C (4/3)
  have hdeg : p.natDegree = 2 := by
    unfold p
    compute_degree <;> norm_num
  have hm : p.Monic := by
    unfold p
    monicity <;> norm_num
  have hroot : aeval (2*c₀) p = 0 := by
    simp [p]
    nlinarith [c₀_eq]
  have hirr : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]
      decide
    · intro q hq
      have hqq : (q:ℝ)^2 + (2/3)*(q:ℝ) - (4/3) = 0 := by
        have hh : q^2+(2/3)*q-(4/3)=0 := by simpa [Polynomial.IsRoot,p] using hq
        have hh' := congrArg (fun x : ℚ => (x : ℝ)) hh
        push_cast at hh'
        exact hh'
      have hp : (2*c₀)^2 + (2/3)*(2*c₀) - (4/3) = 0 := by nlinarith [c₀_eq]
      have hf : ((q:ℝ)-2*c₀)*((q:ℝ)+2*c₀+2/3)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with hf|hf
      · exact irrational_twice_c₀ ⟨q,by linarith⟩
      · exact irrational_twice_c₀ ⟨-q-2/3,by push_cast; linarith⟩
  have he : p = minpoly ℚ (2*c₀) := minpoly.eq_of_irreducible_of_monic hirr hroot hm
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi] at he
  have hc := congrArg (fun q : Polynomial ℚ => q.coeff 1) he
  simp [p,Polynomial.coeff_map] at hc
  have hh : (2 : ℚ) = (3 : ℚ) * ((minpoly ℤ (2*c₀)).coeff 1 : ℚ) := by linarith
  have hh' : (2 : ℤ) = 3 * (minpoly ℤ (2*c₀)).coeff 1 := by exact_mod_cast hh
  omega
lemma peak_no_root_of_unity (t : ℝ) (ht : Real.cos t = c₀) (n : ℕ) (hn : 0 < n) :
    cexp ((t : ℂ) * I) ^ n ≠ 1 := by
  intro h
  let z := cexp ((t : ℂ) * I)
  have hz : IsIntegral ℤ z := IsIntegral.of_pow hn (h ▸ isIntegral_one)
  have hbar : IsIntegral ℤ (star z) := by
    apply IsIntegral.of_pow hn
    rw [← star_pow]
    change IsIntegral ℤ (star (cexp ((t : ℂ)*I)^n))
    rw [h,star_one]
    exact isIntegral_one
  have hsum := hz.add hbar
  have he : z + star z = ((2*c₀ : ℝ) : ℂ) := by
    rw [show z = (Real.cos t : ℂ) + (Real.sin t : ℂ)*I by
      unfold z
      rw [← Complex.cos_add_sin_I]
      simp]
    apply Complex.ext <;> simp [ht]
    ring
  rw [he] at hsum
  apply not_integral_twice_c₀
  exact (RingHom.IsIntegralElem.of_map (g := Complex.ofRealHom) Complex.ofReal_injective hsum)

end
end CoefficientRatio
