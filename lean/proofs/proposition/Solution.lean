import Mathlib.Data.Nat.Factorization.Basic
import Target

open NumberField
open scoped IntermediateField

/-- The order of the quotient of the two root images is the conductor divided by this gcd. -/
private theorem manjuSharma51_order {r p e₁ e₂ m : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hm : 0 < m)
    (hm₂ : ¬ 2 ∣ m) (hmp : ¬ p ∣ m) :
    let n := 2 ^ r * p
    let d := 2 ^ e₁ * p ^ e₂ * m
    n / n.gcd d = 2 ^ (r - e₁) * p ^ (1 - e₂) := by
  dsimp
  have hn : 2 ^ r * p ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hp.ne_zero
  have hd : 2 ^ e₁ * p ^ e₂ * m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)) hm.ne'
  have hg := Nat.gcd_dvd_left (2 ^ r * p) (2 ^ e₁ * p ^ e₂ * m)
  apply Nat.eq_of_factorization_eq
  · exact (Nat.div_pos (Nat.le_of_dvd hn.bot_lt hg) (Nat.gcd_pos_of_pos_left _ hn.bot_lt)).ne'
  · exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)
  intro q
  rw [Nat.factorization_div hg, Nat.factorization_gcd hn hd]
  rw [Nat.factorization_mul (by positivity : 2 ^ r ≠ 0) hp.ne_zero,
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ hp.ne_zero)) hm.ne',
      Nat.factorization_mul (by positivity : 2 ^ e₁ ≠ 0) (pow_ne_zero _ hp.ne_zero),
      Nat.factorization_mul (by positivity : 2 ^ (r - e₁) ≠ 0)
        (pow_ne_zero _ hp.ne_zero)]
  simp only [Nat.prime_two.factorization_pow, hp.factorization_pow, hp.factorization,
    Finsupp.tsub_apply, Finsupp.inf_apply, Finsupp.add_apply]
  rcases eq_or_ne q 2 with rfl | hq₂
  · simp [hp₂, Nat.factorization_eq_zero_of_not_dvd hm₂]
    omega
  rcases eq_or_ne q p with rfl | hqp
  · simp [hp₂, Nat.factorization_eq_zero_of_not_dvd hmp]
    omega
  simp [hq₂, hqp]

/-- In a number field, subtracting one from a primitive root of prime-power order gives a nonunit. -/
private theorem manjuSharma51_not_unit {K : Type*} [Field K] [NumberField K]
    {q k : ℕ} (hq : q.Prime) {w : 𝓞 K} (hw : IsPrimitiveRoot w (q ^ (k + 1))) :
    ¬ IsUnit (w - 1) := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let L := ℚ⟮(w : K)⟯
  let μ : L := IntermediateField.AdjoinSimple.gen ℚ (w : K)
  have hW : IsPrimitiveRoot (w : K) (q ^ (k + 1)) :=
    hw.map_of_injective RingOfIntegers.coe_injective
  have hμ : IsPrimitiveRoot μ (q ^ (k + 1)) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hW
  let : IsCyclotomicExtension {q ^ (k + 1)} ℚ L :=
    hW.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hmap : algebraMap (𝓞 L) (𝓞 K) (hμ.toInteger - 1) = w - 1 := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_one]
    rfl
  let := Algebra.IsIntegral.isLocalHom (𝓞 L) (𝓞 K)
  rw [← hmap]
  intro h
  exact hμ.zeta_sub_one_prime.not_isUnit (isUnit_of_map_unit _ _ h)

private theorem difference_ne_zero {O : Type*} [CommRing O] (pb : PowerBasis ℤ O)
    {σ τ : O →ₐ[ℤ] O} (hστ : σ ≠ τ) : τ pb.gen - σ pb.gen ≠ 0 := by
  exact sub_ne_zero.mpr fun h => hστ (pb.algHom_ext h.symm)

/-- Dividing the difference of the two endomorphisms by its value on the generator
gives an integral twisted derivation whose value on the generator is one. -/
private theorem manjuSharma51_derivation_one {O : Type*} [CommRing O] [IsDomain O]
    (pb : PowerBasis ℤ O) {σ τ : O →ₐ[ℤ] O} (hστ : σ ≠ τ) :
    ∃ D : O →ₗ[ℤ] O, ManjuSharma51.IsDerivation σ τ D ∧ D pb.gen = 1 := by
  let δ := τ pb.gen - σ pb.gen
  have hδ : δ ≠ 0 := difference_ne_zero pb hστ
  have hmul (x y : O) :
      τ (x * y) - σ (x * y) =
        (τ x - σ x) * τ y + σ x * (τ y - σ y) := by
    simp only [map_mul]
    ring
  have hdvd (x : O) : δ ∣ τ x - σ x := by
    have hmem : x ∈ Algebra.adjoin ℤ ({pb.gen} : Set O) := by
      rw [pb.adjoin_gen_eq_top]
      trivial
    refine Algebra.adjoin_induction (p := fun x _ => δ ∣ τ x - σ x) ?_ ?_ ?_ ?_ hmem
    · intro a ha
      rw [Set.mem_singleton_iff.mp ha]
    · intro a
      rw [τ.commutes, σ.commutes, sub_self]
      exact dvd_zero δ
    · rintro a b _ _ ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨c + d, ?_⟩
      simp only [map_add]
      linear_combination hc + hd
    · rintro a b _ _ ⟨c, hc⟩ ⟨d, hd⟩
      refine ⟨c * τ b + σ a * d, ?_⟩
      rw [hmul, hc, hd]
      ring
  choose f hf using hdvd
  let D : O →ₗ[ℤ] O := AddMonoidHom.toIntLinearMap
    { toFun := f
      map_zero' := by
        apply mul_left_cancel₀ hδ
        rw [← hf, mul_zero, map_zero, map_zero, sub_self]
      map_add' := by
        intro x y
        apply mul_left_cancel₀ hδ
        rw [mul_add, ← hf, ← hf, ← hf]
        simp only [map_add]
        ring }
  have hD (x : O) : τ x - σ x = δ * D x := hf x
  refine ⟨D, ?_, ?_⟩
  · intro x y
    apply mul_left_cancel₀ hδ
    rw [← hD, hmul, hD x, hD y]
    ring
  · apply mul_left_cancel₀ hδ
    rw [← hD, mul_one]

theorem wishpool_solution : wishpool_target_prop := by
  intro r p hr hp hp₂ n K _ _ _ _ ζ hζ z σ τ hστ
    u v e₁ e₂ m hu hnᵤ hv hnᵥ hcu hcv hσ hτ hm hm₂ hmp he hcase
  let d := 2 ^ e₁ * p ^ e₂ * m
  have horder : IsPrimitiveRoot (z ^ d) (2 ^ (r - e₁) * p ^ (1 - e₂)) := by
    rw [← manjuSharma51_order hp hp₂ hm hm₂ hmp]
    apply hζ.toInteger_isPrimitiveRoot.pow_div_gcd
    exact (Nat.gcd_pos_of_pos_left _ (NeZero.pos n)).ne'
  have hnonunit : ¬ IsUnit (z ^ d - 1) := by
    rcases hcase with ⟨_, he₁, he₂⟩ | ⟨he₁, he₂⟩
    · obtain ⟨k, hk⟩ : ∃ k, r - e₁ = k + 1 := ⟨r - e₁ - 1, by omega⟩
      rw [hk, Nat.sub_eq_zero_of_le he₂, pow_zero, mul_one] at horder
      exact manjuSharma51_not_unit Nat.prime_two horder
    · rw [Nat.sub_eq_zero_of_le he₁, pow_zero, one_mul, he₂, Nat.sub_zero] at horder
      exact manjuSharma51_not_unit hp (k := 0) horder
  have hdiff : τ z - σ z = z ^ u * (z ^ d - 1) := by
    rw [hσ, hτ, he, ← show d = 2 ^ e₁ * p ^ e₂ * m from rfl, pow_add, mul_sub, mul_one]
  let pb := hζ.integralPowerBasis
  have hgen : pb.gen = z := hζ.integralPowerBasis_gen
  obtain ⟨D, hD, hDz⟩ := manjuSharma51_derivation_one pb hστ
  rw [hgen] at hDz
  refine ⟨D, hD, ?_⟩
  rintro ⟨γ, hγ⟩
  have h₁ : 1 = (τ z - σ z) * γ := by
    rw [← hDz, hγ z]
    ring
  have hunit := isUnit_iff_dvd_one.mpr (show τ z - σ z ∣ 1 from ⟨γ, h₁⟩)
  rw [hdiff] at hunit
  exact hnonunit (isUnit_of_mul_isUnit_right hunit)
