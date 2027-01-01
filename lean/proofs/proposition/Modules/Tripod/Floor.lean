import Tripod.Bounds

namespace Tripod

open PowerSeries

noncomputable def partialFloor (n : ℕ) : PowerSeries ℤ :=
  1 - X + X^4 + ∑ i ∈ Finset.range n, X^(4*i+2) * floorBlock X

noncomputable def weight (n : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range n, X^(4*i+2) * gain i

theorem weightFirst (n : ℕ) (hn : 0 < n) : weight n = X^4 := by
  unfold weight
  rw [Finset.sum_eq_single 0]
  · simp [gain, ← pow_add]
  · intro i _ hi
    simp [gain, hi]
  · simp [hn]

theorem pairedLower (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1) (n : ℕ) (hn : 0 < n)
    (i : ℕ) (hi : i ≤ 2*n) :
    coeff i (partialFloor n) ≤ coeff i ((1+X) * halfSum g (2*n+1)) := by
  rw [halfSum, pairedSum X (segment g 0) sideInv (by simp [segment])
    (segmentStep g unit) sideCancel n, map_add, coeff_X_pow_mul',
    ite_eq_right (by omega : ¬2*n+1 ≤ i), add_zero]
  rw [partialFloor, ← weightFirst n hn]
  unfold weight
  have pe : ∀ k, (X^(2*k+1) : PowerSeries ℤ)^2 = X^(4*k+2) := by
    intro k
    rw [← pow_mul, show (2*k+1)*2=4*k+2 by omega]
  simp only [pe]
  rw [add_assoc, ← Finset.sum_add_distrib, map_add, map_add]
  apply add_le_add_right
  rw [map_sum, map_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add, add_comm (gain j), ← sub_nonneg, ← map_sub, ← mul_sub]
  exact positiveMul (positivePower (4*j+2)) (blockForSum g unit j) i

noncomputable def repeating : PowerSeries ℤ := (2+X) * positiveDen 2

noncomputable def benchmark : PowerSeries ℤ :=
  1-X+X^2 + X^4 * repeating

theorem repeatingStep : (1-X^2) * repeating = 2+X := by
  rw [repeating, mul_left_comm, denCancel _ (by omega), mul_one]

theorem repeatingBound (i : ℕ) : 1 ≤ coeff i repeating := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := congrArg (coeff i) repeatingStep
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', map_add,
      show (2 : PowerSeries ℤ) = 1+1 by ring, map_add, coeff_one, coeff_X] at h
    by_cases hi : 2 ≤ i
    · rw [ite_eq_left hi, ite_eq_right (by omega : i ≠ 0),
        ite_eq_right (by omega : i ≠ 1)] at h
      have := ih (i-2) (by omega)
      omega
    rw [ite_eq_right hi] at h
    split at h <;> split at h <;> omega

theorem floorCompare (n : ℕ) :
    (1-X^4) * partialFloor n =
      (1-X^4) * benchmark + X^5 - X^(4*n+2) * floorBlock X := by
  unfold partialFloor benchmark
  have h := sumFloor (X : PowerSeries ℤ) n
  rw [pow_add X (4*n) 2]
  unfold floorBlock at *
  linear_combination h - X^4 * (1+X^2) * repeatingStep

theorem floorDominates (n i : ℕ) (hi : i ≤ 2*n) :
    coeff i benchmark ≤ coeff i (partialFloor n) := by
  have h := floorCompare n
  have he : partialFloor n = benchmark + X^5 * positiveDen 4 -
      X^(4*n+2) * (floorBlock X * positiveDen 4) := by
    linear_combination positiveDen 4 * h + (benchmark - partialFloor n) * denCancel 4 (by omega)
  rw [he, map_sub, coeff_X_pow_mul', ite_eq_right (by omega : ¬4*n+2 ≤ i), sub_zero,
    map_add]
  exact le_add_of_nonneg_right (positiveMul (positivePower _) (denPositive _ (by omega)) i)

theorem repeatingEven (i : ℕ) (he : i % 2 = 0) : 1 < coeff i repeating := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := congrArg (coeff i) repeatingStep
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', map_add,
      show (2 : PowerSeries ℤ) = 1+1 by ring, map_add, coeff_one, coeff_X] at h
    by_cases hi : 2 ≤ i
    · rw [ite_eq_left hi, ite_eq_right (by omega : i ≠ 0),
        ite_eq_right (by omega : i ≠ 1)] at h
      have := ih (i-2) (by omega) (by omega)
      omega
    rw [ite_eq_right hi, ite_eq_left (by omega : i = 0), ite_eq_right (by omega : i ≠ 1)] at h
    omega

theorem benchmarkBound (i : ℕ) (hi : 2 ≤ i) :
    (if i = 3 then -1 else 0) < coeff i benchmark ∧ (3 < i → i % 2 = 0 → 1 < coeff i benchmark) := by
  rw [benchmark, map_add, map_add, map_sub, coeff_one, coeff_X, coeff_X_pow, coeff_X_pow_mul',
    ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1)]
  by_cases h : 4 ≤ i
  · rw [ite_eq_left h, ite_eq_right (by omega : i ≠ 2)]
    rw [ite_eq_right (by omega : i ≠ 3)]
    simp only [sub_zero, add_zero, zero_add]
    have := repeatingBound (i-4)
    constructor
    · exact lt_of_lt_of_le zero_lt_one this
    · intro _ he
      exact repeatingEven _ (by omega)
  rw [ite_eq_right h]
  by_cases h' : i = 2
  · rw [ite_eq_left h']
    omega
  rw [ite_eq_right h', ite_eq_left (by omega : i = 3)]
  omega

theorem signAtDegree (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1)
    (n : ℕ) (hn : 2 ≤ n) :
    0 < coeff n (segment g 0 (2*n+1) * halfSum g (2*n+1)) := by
  let f := (1+X) * halfSum g (2*n+1)
  have lo (i : ℕ) (hi : i ≤ n) : coeff i benchmark ≤ coeff i f :=
    le_trans (floorDominates n i (by omega)) (pairedLower g unit n (by omega) i (by omega))
  have hb (i : ℕ) (hi : i ≤ n) (hp : 2 ≤ i) : (if i = 3 then -1 else 0) < coeff i f :=
    lt_of_lt_of_le (benchmarkBound i hp).1 (lo i hi)
  have hr (i : ℕ) (hi : i ≤ n) (hp : 3 < i) (hev : i % 2 = 0) : 1 < coeff i f :=
    lt_of_lt_of_le ((benchmarkBound i (by omega )).2 hp hev) (lo i hi)
  obtain ⟨start, loss⟩ := halfBoundaries g unit n (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hx := (oddFactors f n loss start hb hr j).2.1 (by omega) n le_rfl hn
  have he := oddBridge g unit (halfSum g (2*n+1)) n j (by omega)
  rw [show 2*(j+1)+1 = 2*n+1 by omega] at he
  exact he.symm ▸ hx

end Tripod
