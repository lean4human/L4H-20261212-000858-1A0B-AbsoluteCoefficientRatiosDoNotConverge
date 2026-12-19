import Decay

open Polynomial Complex Filter
open scoped Topology

namespace CoefficientRatio
noncomputable section

def coeffNorm (p : ℝ[X]) : ℝ := p.sum fun _ a => |a|

lemma coeffNorm_range (p : ℝ[X]) {N : ℕ} (hN : p.natDegree < N) :
    coeffNorm p = ∑ i ∈ Finset.range N, |p.coeff i| :=
  p.sum_over_range' (fun _ => abs_zero) N hN

lemma coeffNorm_nonneg (p : ℝ[X]) : 0 ≤ coeffNorm p := by
  unfold coeffNorm
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma coeffNorm_add (p q : ℝ[X]) : coeffNorm (p+q) ≤ coeffNorm p + coeffNorm q := by
  let N := max p.natDegree q.natDegree+1
  have hp : p.natDegree < N := by dsimp [N]; omega
  have hq : q.natDegree < N := by dsimp [N]; omega
  have hsum : (p+q).natDegree < N := (natDegree_add_le p q).trans_lt (by dsimp [N]; omega)
  rw [coeffNorm_range _ hsum,coeffNorm_range _ hp,coeffNorm_range _ hq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact abs_add_le _ _

lemma coeffNorm_neg (p : ℝ[X]) : coeffNorm (-p) = coeffNorm p := by
  have h : (-p).natDegree < p.natDegree+1 := by simp
  rw [coeffNorm_range _ h,coeffNorm_range _ (Nat.lt_succ_self _)]
  simp

lemma coeffNorm_sub (p q : ℝ[X]) :
    |coeffNorm p - coeffNorm q| ≤ coeffNorm (p-q) := by
  have h₁ := coeffNorm_add (p-q) q
  rw [sub_add_cancel] at h₁
  have h₂ := coeffNorm_add (q-p) p
  rw [sub_add_cancel,← neg_sub p q,coeffNorm_neg] at h₂
  rw [abs_le]
  constructor <;> linarith

lemma coeffNorm_C_mul (a : ℝ) (p : ℝ[X]) : coeffNorm (C a*p) = |a| * coeffNorm p := by
  rw [coeffNorm_range _ ((natDegree_C_mul_le a p).trans_lt (Nat.lt_succ_self _)),
    coeffNorm_range _ (Nat.lt_succ_self _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul,abs_mul]

lemma coeffNorm_X_pow_mul (k : ℕ) (p : ℝ[X]) :
    coeffNorm (X^k*p) = coeffNorm p := by
  have h : (X^k*p).natDegree < p.natDegree+1+k := by
    have hh := natDegree_mul_le (p := (X:ℝ[X])^k) (q := p)
    rw [natDegree_X_pow] at hh
    omega
  rw [coeffNorm_range _ h,coeffNorm_range _ (Nat.lt_succ_self _)]
  rw [Nat.add_comm,Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range k, |(X^k*p).coeff i|) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [coeff_X_pow_mul',ite_eq_right (by omega : ¬k ≤ i),abs_zero]
  rw [hz,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_X_pow_mul',ite_eq_left (by omega : k ≤ k+i),Nat.add_sub_cancel_left]

lemma coeffNorm_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) :
    coeffNorm (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coeffNorm (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (coeffNorm_add _ _).trans (add_le_add_right ih _)

lemma coeffNorm_mul (p q : ℝ[X]) : coeffNorm (p*q) ≤ coeffNorm p*coeffNorm q := by
  have hp : p = ∑ i ∈ p.support, C (p.coeff i)*X^i :=
    (sum_C_mul_X_pow_eq p).symm
  conv_lhs => rw [hp,Finset.sum_mul]
  refine (coeffNorm_sum p.support _).trans_eq ?_
  unfold coeffNorm
  change (∑ i ∈ p.support, coeffNorm (C (p.coeff i)*X^i*q)) = _
  simp_rw [mul_assoc,coeffNorm_C_mul,coeffNorm_X_pow_mul]
  rw [← Finset.sum_mul]
  rfl

lemma eval_le_coeffNorm (p : ℝ[X]) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖p.eval₂ Complex.ofRealHom w‖ ≤ coeffNorm p := by
  rw [eval₂_eq_sum,coeffNorm,Polynomial.sum,Polynomial.sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp [norm_pow,hw,Complex.norm_real,Real.norm_eq_abs]

lemma coeffNorm_q_decay : Tendsto (fun n : ℕ => coeffNorm (q*P^n)) atTop (𝓝 0) := by
  have hP : P.natDegree ≤ 3 := by
    unfold P
    compute_degree
  have hq : q.natDegree ≤ 2 := by
    unfold q
    compute_degree
  have hN (n : ℕ) : (q*P^n).natDegree < 3*n+3 := by
    have hm := natDegree_mul_le (p := q) (q := P^n)
    have hn := natDegree_pow_le (p := P) (n := n)
    nlinarith
  have hbound (n : ℕ) : (coeffNorm (q*P^n))^2 ≤ (3*n+3 : ℝ) *
      (∫ t in (0:ℝ)..2*Real.pi, ‖value (q*P^n) t‖^2)/(2*Real.pi) := by
    rw [coeffNorm_range _ (hN n),integral_value_sq _ (hN n)]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (3*n+3)) (f := fun i => |(q*P^n).coeff i|)
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sq_abs] at h
    convert h using 1
    field_simp [Real.pi_ne_zero]
  have ht : Tendsto (fun n : ℕ => (3*n+3 : ℝ) *
      (∫ t in (0:ℝ)..2*Real.pi, ‖value (q*P^n) t‖^2)/(2*Real.pi)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => (3:ℝ)) atTop (𝓝 3) := tendsto_const_nhds
    have hv := tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)
    have hf := (hc.add hv).mul integral_decay
    rw [add_zero,mul_zero] at hf
    have hd := hf.div_const (2*Real.pi)
    rw [zero_div] at hd
    apply hd.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hsq := squeeze_zero (fun n => sq_nonneg _) hbound ht
  have hg := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  change Tendsto (fun n : ℕ => Real.sqrt (coeffNorm (q*P^n)^2)) atTop (𝓝 (Real.sqrt 0)) at hg
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (coeffNorm_nonneg _),Real.sqrt_zero] using hg

end
end CoefficientRatio
