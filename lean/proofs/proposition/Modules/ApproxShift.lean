import DensePeak

open Polynomial Complex Filter
open scoped Topology
namespace CoefficientRatio
noncomputable section

lemma q_value_zero : value q theta = 0 := by
  have h := norm_value_q theta
  rw [cos_theta,sub_self] at h
  norm_num at h
  exact h

lemma z_im : (z theta).im = Real.sin theta := by
  simp [z,Complex.exp_mul_I, ← Complex.ofReal_sin]

lemma z_re : (z theta).re = c₀ := by
  simp [z,Complex.exp_mul_I,← Complex.ofReal_cos,cos_theta]

def Kbound : ℝ := 1+2/|Real.sin theta|

lemma Kbound_pos : 0 < Kbound := by
  unfold Kbound
  have hs : 0 < |Real.sin theta| := abs_pos.mpr sin_theta_ne
  positivity

lemma linear_norm_bound (r : ℝ[X]) (hr : r.natDegree ≤ 1) :
    coeffNorm r ≤ Kbound * ‖value r theta‖ := by
  obtain ⟨a,b,he⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
  rw [he]
  have hv : value (C a*X+C b) theta = (a:ℂ)*z theta+b := by simp [value]
  have ha : |a| ≤ ‖value (C a*X+C b) theta‖ / |Real.sin theta| := by
    have hh := Complex.abs_im_le_norm (value (C a*X+C b) theta)
    rw [hv] at hh
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,z_im,abs_mul] at hh
    rw [← hv] at hh
    exact (le_div_iff₀ (abs_pos.mpr sin_theta_ne)).2 hh
  have hb : |b| ≤ ‖value (C a*X+C b) theta‖ + |a| := by
    have hh : (b:ℂ) = value (C a*X+C b) theta - (a:ℂ)*z theta := by rw [hv]; ring
    have h := norm_sub_le (value (C a*X+C b) theta) ((a:ℂ)*z theta)
    rw [← hh,norm_mul,z_norm,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h
  have hN : (C a*X+C b).natDegree < 2 := by
    compute_degree ; norm_num
  rw [coeffNorm_range _ hN,Finset.sum_range_succ,Finset.sum_range_one]
  change |(C a*X+C b).coeff 0| + |(C a*X+C b).coeff 1| ≤ _
  simp only [coeff_add,coeff_C_mul,coeff_X_zero,coeff_X_one,mul_zero,mul_one,coeff_C,ite_true,zero_add,add_zero,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  unfold Kbound
  calc
    _ ≤ ‖value (C a*X+C b) theta‖ + 2*|a| := by linarith
    _ ≤ ‖value (C a*X+C b) theta‖ + 2*(‖value (C a*X+C b) theta‖ / |Real.sin theta|) := by linarith
    _ = _ := by ring

lemma approximate_polynomial {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ h r : ℝ[X], P-X^k=q*h+r ∧ coeffNorm r ≤ ε := by
  obtain ⟨k,hk⟩ := approximate_shift (div_pos hε Kbound_pos)
  let h := (P-X^k) /ₘ q
  let r := (P-X^k) %ₘ q
  have hm : q.Monic := by unfold q; monicity <;> norm_num
  have hdeg : q.natDegree = 2 := by unfold q; compute_degree <;> norm_num
  have hr : r.natDegree ≤ 1 := by
    have hlt := degree_modByMonic_lt (P-X^k) hm
    rw [degree_eq_natDegree hm.ne_zero,hdeg] at hlt
    have := natDegree_le_of_degree_le (show r.degree ≤ 1 by exact Order.lt_succ_iff.mp hlt)
    exact this
  have he : P-X^k = q*h+r := by rw [add_comm]; exact (modByMonic_add_div _ _).symm
  have hval : value r theta = value P theta-z theta^k := by
    have hh := congrArg (fun p => value p theta) he
    simp only [value,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_mul] at hh
    have hq := q_value_zero
    unfold value at hq
    rw [hq,zero_mul,zero_add] at hh
    exact hh.symm
  refine ⟨k,h,r,he,?_⟩
  apply (linear_norm_bound r hr).trans
  rw [hval]
  exact (lt_div_iff₀' Kbound_pos).mp hk |>.le

lemma norm_P_pow_ge_one (n : ℕ) : 1 ≤ coeffNorm (P^n) := by
  have h := eval_le_coeffNorm (P^n) (z theta) (z_norm theta)
  rw [eval₂_pow,norm_pow] at h
  change ‖value P theta‖^n ≤ _ at h
  simpa [peak_value_unit] using h

lemma ratio_tendsto :
    Tendsto (fun n : ℕ => coeffNorm (P^(n+1))/coeffNorm (P^n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,h,r,he,hr⟩ := approximate_polynomial (show 0 < ε/2 by positivity)
  have H (n : ℕ) : |coeffNorm (P^(n+1))-coeffNorm (P^n)| ≤
      coeffNorm h * coeffNorm (q*P^n) + (ε/2)*coeffNorm (P^n) := by
    have hh := coeffNorm_sub (P^(n+1)) (X^k*P^n)
    rw [coeffNorm_X_pow_mul] at hh
    refine hh.trans ?_
    rw [show P^(n+1)-X^k*P^n = h*(q*P^n)+r*P^n by
      rw [pow_succ',← sub_mul,he,add_mul]; ring]
    exact (coeffNorm_add _ _).trans
      (add_le_add (coeffNorm_mul _ _) ((coeffNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hr (coeffNorm_nonneg _))))
  have hl : Tendsto (fun n : ℕ => coeffNorm h * coeffNorm (q*P^n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := coeffNorm h)).mul coeffNorm_q_decay
  have hsmall := (Metric.tendsto_nhds.mp hl) (ε/2) (by positivity)
  filter_upwards [hsmall] with n hn
  have hpos : 0 < coeffNorm (P^n) := zero_lt_one.trans_le (norm_P_pow_ge_one n)
  rw [Real.dist_eq,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  have hsmall' : coeffNorm h * coeffNorm (q*P^n) < ε/2 := by
    simpa [Real.dist_eq,abs_of_nonneg (coeffNorm_nonneg _)] using hn
  have hH := H n
  nlinarith [norm_P_pow_ge_one n]

end
end CoefficientRatio
