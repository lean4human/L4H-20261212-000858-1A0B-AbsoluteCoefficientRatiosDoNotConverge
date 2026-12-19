import Target
import ApproxShift

open Polynomial Filter CoefficientRatio
open scoped BigOperators Topology

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ ¬ ∃ L : ℝ, _
  apply not_not.mpr
  refine ⟨M,?_⟩
  let p : ℤ[X] := 1 + X - X^3
  let a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (3*n+1), ((p^n).coeff j).natAbs
  change Tendsto (fun n : ℕ => (a (n+1):ℝ)/(a n:ℝ)) atTop (𝓝 M)
  have hd : p.natDegree ≤ 3 := by unfold p; compute_degree
  have hP : P = C M⁻¹ * p.map (Int.castRingHom ℝ) := by simp [P,p]
  have hn (n : ℕ) : coeffNorm (p.map (Int.castRingHom ℝ) ^ n) = (a n:ℝ) := by
    have hdeg : (p.map (Int.castRingHom ℝ)^n).natDegree < 3*n+1 :=
      ((natDegree_pow_le (p := p.map (Int.castRingHom ℝ)) (n := n)).trans
        (Nat.mul_le_mul_left _ (natDegree_map_le.trans hd))).trans_lt (by omega)
    rw [coeffNorm_range _ hdeg]
    simp [a,← Polynomial.map_pow,Polynomial.coeff_map,Nat.cast_natAbs]
  have he (n : ℕ) : coeffNorm (P^n) = (M⁻¹)^n * (a n:ℝ) := by
    rw [hP,mul_pow,← C_pow,coeffNorm_C_mul,hn,abs_of_nonneg]
    positivity [M_pos]
  have h := ratio_tendsto.const_mul M
  rw [mul_one] at h
  refine h.congr (fun n => ?_)
  simp only [he]
  rw [pow_succ]
  field_simp [M_pos.ne']
