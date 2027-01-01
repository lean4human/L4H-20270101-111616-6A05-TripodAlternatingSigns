import Target
import Tripod.Floor

open PowerSeries

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let g := tripodGeometric (-1)
  have h (i : ℕ) : (1 + X^(i+1)) * g (i+1) = 1 := by
    apply Tripod.geometricCancel _ (by omega)
    intro j
    rw [show g (i+1) = PowerSeries.mk (fun t =>
      if (i+1) ∣ t then (-1 : ℤ) ^ (t/(i+1)) else 0) from rfl, coeff_mk]
  unfold tripodCoeff
  rw [Tripod.signedReduction _ g h n (by simp only [tripodTrunc, Tripod.truncated,
    Tripod.segment, Nat.one_mul, Nat.zero_add, g])]
  apply Tripod.signAtDegree _ _ n hn
  intro i
  simpa only [map_mul, map_add, map_one, map_pow, rescale_neg_one_X] using
    congrArg (rescale (-1 : ℤ)) (h i)
