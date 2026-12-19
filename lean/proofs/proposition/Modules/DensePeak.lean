import IrrationalPeak
import CoeffNorm

open Complex Polynomial Filter Set
open scoped Topology

namespace CoefficientRatio
noncomputable section

def theta : ℝ := Real.arccos c₀
lemma cos_theta : Real.cos theta = c₀ :=
  Real.cos_arccos (by linarith [c₀_bounds.1]) c₀_bounds.2.le

lemma sin_theta_ne : Real.sin theta ≠ 0 := by
  intro h
  have hs := Real.sin_sq_add_cos_sq theta
  rw [h,cos_theta] at hs
  have hc := c₀_bounds
  nlinarith

lemma peak_value_unit : ‖value P theta‖ = 1 := by
  have h := (norm_f_eq_iff theta).2 cos_theta
  have hs := norm_value_P theta
  unfold rho at hs
  rw [h,div_self (pow_ne_zero _ M_pos.ne')] at hs
  nlinarith [norm_nonneg (value P theta)]

lemma dense_peak : DenseRange (fun n : ℕ => Circle.exp theta ^ n) := by
  have hp : 0 < 2*Real.pi := by positivity
  let : Fact (0 < 2*Real.pi) := ⟨hp⟩
  let a : AddCircle (2*Real.pi) := theta
  have he : AddCircle.toCircle a = Circle.exp theta := by
    change AddCircle.toCircle (theta : AddCircle (2*Real.pi)) = _
    rw [AddCircle.toCircle_apply_mk,div_self hp.ne',one_mul]
  have ha : addOrderOf a = 0 := by
    by_contra hne
    have hpos := Nat.pos_of_ne_zero hne
    have hh := addOrderOf_nsmul_eq_zero a
    have h := congrArg (AddCircle.toCircle (T := 2*Real.pi)) hh
    rw [AddCircle.toCircle_nsmul,AddCircle.toCircle_zero,he] at h
    have h' := congrArg (fun x : Circle => (x:ℂ)) h
    apply peak_no_root_of_unity theta cos_theta _ hpos
    simpa [z,Circle.coe_exp] using h'
  have hd := AddCircle.denseRange_zsmul_iff.mpr ha
  have hd' := denseRange_zsmul_iff_nsmul.mp hd
  have hmap : DenseRange (AddCircle.toCircle (T := 2*Real.pi)) := by
    convert (AddCircle.homeomorphCircle hp.ne').surjective.denseRange using 1
    funext x
    exact (AddCircle.homeomorphCircle_apply hp.ne' x).symm
  have h := hmap.comp hd' AddCircle.continuous_toCircle
  convert h using 1
  funext n
  simp [Function.comp_apply,AddCircle.toCircle_nsmul,he]

lemma approximate_shift {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ‖value P theta-z theta^k‖ < ε := by
  let w : Circle := ⟨value P theta,by simp [Submonoid.unitSphere,peak_value_unit]⟩
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp dense_peak w ε hε
  refine ⟨k,?_⟩
  change dist w (Circle.exp theta ^ k : Circle) < ε at hk
  convert hk using 1
  rw [show dist w (Circle.exp theta ^ k : Circle) =
      dist (w:ℂ) ((Circle.exp theta ^ k : Circle):ℂ) from rfl,dist_eq_norm]
  simp [w,z,Circle.coe_exp]

end
end CoefficientRatio
