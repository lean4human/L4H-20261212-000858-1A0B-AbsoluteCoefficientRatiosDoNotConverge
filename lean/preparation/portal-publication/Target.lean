import Mathlib

open scoped BigOperators Topology

def wishpool_target_prop : Prop :=
  let p : Polynomial ℤ := 1 + Polynomial.X - Polynomial.X ^ 3
  let a : ℕ → ℕ := fun n =>
    ∑ j ∈ Finset.range (3 * n + 1), ((p ^ n).coeff j).natAbs
  ¬ ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
      Filter.atTop (𝓝 L)
