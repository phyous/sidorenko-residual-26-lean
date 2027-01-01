/- Copyright (c) 2026. Apache-2.0; see LICENSE and NOTICE. -/
/- Modified January 1, 2027 from Priyam Awasthi's SpansBridge.lean
(c326ddc2c43c13a4cdb2691b86031a6d9533a29a), Apache-2.0. See NOTICE.
Lift the all-step amortization theorem to actual profile counts. -/
import Bridge.Exponents
namespace SidorenkoSpansBridge

open Module Submodule
open scoped BigOperators
open OAI.SidorenkoCounterexample

section MainBridge
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable [Fintype K] [Finite E] (ω : LinearMap.BilinForm K E)

/-- The canonical bridge constant `2^28 * 65^56`, completely independent of `D` and `q`. -/
def bridgeFactor : ℝ := 2 ^ 28 * 65 ^ 56

theorem one_le_bridgeFactor : (1 : ℝ) ≤ bridgeFactor := by
  unfold bridgeFactor
  have h1 : (1 : ℝ) ≤ 2 ^ 28 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 65 ^ 56 := one_le_pow₀ (by norm_num)
  nlinarith

theorem one_le_lagrangianConstant (D : ℕ) : (1 : ℝ) ≤ lagrangianConstant D := by
  unfold lagrangianConstant
  have h1 : (1 : ℝ) ≤ (D : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  nlinarith

/-- Cardinality with an additional two powers of the field size per active pair. -/
theorem nondirectPairProfile_card_bound_sparse_8
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (hSparse : (activePairs h).length + 9 ≤ D) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + (8 - 2 * ((activePairs h).length : ℝ))) := by
  classical
  let es := (slotEdges h).reverse
  let m := (activePairs h).length
  let C : ℝ := 8 - 2 * (m : ℝ)
  change _ ≤ _ * (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)
  have hm_le : m ≤ 28 := activePairs_length_le h
  have hes_len : es.length = 2 * m := by
    simp [es, slotEdges_length, m]
  have hq_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hes_sort : ∀ e ∈ es, e.1 < e.2 := by
    intro e he
    have hm' : e ∈ slotEdges h := List.mem_reverse.mp he
    exact Sidorenko.allowed_member_sorted e (slotEdges_mem_allowed hm')
  have hes_allowed : ∀ e ∈ es, e ∈ Sidorenko.allowed := by
    intro e he
    exact slotEdges_mem_allowed (List.mem_reverse.mp he)
  -- Type of valid (L, basis) pairs and their trace-indexed codomain.
  let Total := Σ L : NonDirectPairProfile ω h, ValidBasis ω h L
  let planOf (ss : Fin es.length → StepSig) := mkPlan es (List.ofFn ss)
  let PlanFiber (ss : Fin es.length → StepSig) :=
    Σ xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs},
      FamilyContainment ω (pairSpaceOfEntries (K := K) xs.val)
  -- Step 1: Lower bound `Total` by `q^(4m) / 2^m * Nat.card (NonDirectPairProfile ω h)`.
  have htotal_lower :
      (Nat.card (NonDirectPairProfile ω h) : ℝ) *
          ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m) ≤
        (Nat.card Total : ℝ) := by
    letI : Fintype (NonDirectPairProfile ω h) := Fintype.ofFinite _
    letI (L : NonDirectPairProfile ω h) : Fintype (ValidBasis ω h L) := Fintype.ofFinite _
    simp only [Total, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    calc
      (Fintype.card (NonDirectPairProfile ω h) : ℝ) *
          ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m)
        = ∑ _L : NonDirectPairProfile ω h,
            ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m) := by simp
      _ ≤ ∑ L : NonDirectPairProfile ω h, (Fintype.card (ValidBasis ω h L) : ℝ) :=
            Finset.sum_le_sum fun L _ => by
              simpa only [Nat.card_eq_fintype_card, m] using validBasis_card_lower ω h2 h L
  -- Step 2: Encode each `(L, b)` into its signature trace, entry list, and containing Lagrangians.
  let encodeSig (x : Total) : Fin es.length → StepSig := fun k =>
    let xs := Sidorenko.placed (toOptionBasis ω h x.1 x.2)
    have hlen : (extractSigs (K := K) xs).length = es.length := by
      rw [extractSigs_length]
      have hf := placed_toOptionBasis_map_fst ω h x.1 x.2
      have h := congrArg List.length hf
      simpa only [List.length_map] using h
    (extractSigs (K := K) xs)[k.val]'(by rw [hlen]; exact k.isLt)
  have hofFn_encodeSig (x : Total) :
      List.ofFn (encodeSig x) =
        extractSigs (K := K) (Sidorenko.placed (toOptionBasis ω h x.1 x.2)) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, extractSigs_length]
      have hlen_eq := congrArg List.length (placed_toOptionBasis_map_fst ω h x.1 x.2)
      have h' : (Sidorenko.placed (toOptionBasis ω h x.1 x.2)).length = es.length := by
        simpa only [List.length_map] using hlen_eq
      exact h'.symm
    · intro i h1 h2
      simp [encodeSig]
  let encode (x : Total) : Σ ss : Fin es.length → StepSig, PlanFiber ss := by
    refine ⟨encodeSig x, ?_⟩
    let xs := Sidorenko.placed (toOptionBasis ω h x.1 x.2)
    have hf : xs.map Prod.fst = es := placed_toOptionBasis_map_fst ω h x.1 x.2
    have hmat : MatchesPlan ω (planOf (encodeSig x)) xs := by
      dsimp only [planOf]
      rw [hofFn_encodeSig x, ← hf]
      exact matchesPlan_extractSigs ω h x.1 x.2 [] xs rfl
    have hcont : FamilyContainment ω (pairSpaceOfEntries (K := K) xs) := by
      intro a
      refine ⟨x.1.val.val a,?_⟩
      rw [pairSpaceOfEntries_placed_eq ω h hh hsupp x.1 x.2]
      exact incidentPairSpaces_le ω x.1.val.val a
    exact ⟨⟨xs, hmat⟩, hcont⟩
  have henc_inj : Function.Injective encode := by
    intro ⟨L₁, b₁⟩ ⟨L₂, b₂⟩ heq
    have hLval : L₁.val.val = L₂.val.val := by
      have hsub := congrArg (fun z : Σ ss, PlanFiber ss => fun a => (z.2.2 a).val) heq
      simpa only [encode] using hsub
    have hL : L₁ = L₂ := Subtype.ext (Subtype.ext hLval)
    subst hL
    have hxs : Sidorenko.placed (toOptionBasis ω h L₁ b₁) =
        Sidorenko.placed (toOptionBasis ω h L₁ b₂) :=
      congrArg (fun z : Σ ss, PlanFiber ss => z.2.1.val) heq
    have hflat : Sidorenko.allowed.flatMap (Sidorenko.pairSlots (toOptionBasis ω h L₁ b₁)) =
        Sidorenko.allowed.flatMap (Sidorenko.pairSlots (toOptionBasis ω h L₁ b₂)) := by
      unfold Sidorenko.placed at hxs
      exact List.reverse_injective hxs
    have hsame : ∀ e ∈ Sidorenko.allowed,
        (toOptionBasis ω h L₁ b₁ e).isSome = (toOptionBasis ω h L₁ b₂ e).isSome := by
      intro e _
      by_cases ha : e ∈ activePairs h <;> simp [toOptionBasis, ha]
    have hopt := flatMap_pairSlots_inj Sidorenko.allowed_nodup hsame hflat
    have hb : b₁ = b₂ := by
      funext ⟨e, he⟩
      have ho := hopt e (activePairs_mem_allowed he)
      simp only [toOptionBasis, he, ↓reduceDIte, Option.some.injEq] at ho
      exact Subtype.ext ho
    subst hb; rfl
  -- Step 3: Bound every signature fiber.
  have hfiber_bound (ss : Fin es.length → StepSig) :
      (Nat.card {x : Total // encodeSig x = ss} : ℝ) ≤
        (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) := by
    by_cases hex : Nonempty {x : Total // encodeSig x = ss}
    · obtain ⟨⟨⟨L₀, b₀⟩, hss₀⟩⟩ := hex
      let xs₀ := Sidorenko.placed (toOptionBasis ω h L₀ b₀)
      have hf₀ : xs₀.map Prod.fst = es := placed_toOptionBasis_map_fst ω h L₀ b₀
      have hmat₀ : MatchesPlan ω (planOf ss) xs₀ := by
        change MatchesPlan ω (mkPlan es (List.ofFn ss)) xs₀
        rw [← hss₀, hofFn_encodeSig ⟨L₀, b₀⟩, ← hf₀]
        exact matchesPlan_extractSigs ω h L₀ b₀ [] xs₀ rfl
      have hpsort : ∀ p ∈ planOf ss, p.1.1 < p.1.2 := by
        intro p hp
        have hm' : p.1 ∈ (planOf ss).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
        rw [mkPlan_map_fst es (List.ofFn ss) (by simp)] at hm'
        exact hes_sort p.1 hm'
      -- Bound the codomain fiber `PlanFiber ss`.
      haveI : Finite {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs} :=
        matchesPlan_finite ω (planOf ss)
      have hcont_bound :
          ∀ xs : {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs},
            (Nat.card (FamilyContainment ω (pairSpaceOfEntries (K := K) xs.val)) : ℝ) ≤
              (lagrangianConstant D) ^ 13 *
                (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
                (Fintype.card K : ℝ) ^ containmentExponent D (fun a => planLocalDim a (planOf ss)) := by
        intro xs
        have hall_xs : ∀ ex ∈ xs.val, ex.1 ∈ Sidorenko.allowed := by
          intro ex hex'
          have hm' : ex.1 ∈ xs.val.map Prod.fst := List.mem_map.mpr ⟨ex, hex', rfl⟩
          rw [matchesPlan_map_fst ω xs.property,
            mkPlan_map_fst es (List.ofFn ss) (by simp)] at hm'
          exact hes_allowed ex.1 hm'
        refine familyContainment_card_bound ω h2 ha hω D hD _ _ (fun a => ?_)
        rw [incidentSpan_pairSpaceOfEntries_eq xs.val hall_xs a]
        exact matchesPlan_localDim ω xs.property hpsort a
      let finj : {x : Total // encodeSig x = ss} → PlanFiber ss := fun ⟨x, hx⟩ =>
        hx ▸ (encode x).2
      have hfinj : Function.Injective finj := by
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        apply Subtype.ext
        apply henc_inj
        have h1 : encode x₁ = ⟨ss, finj ⟨x₁, hx₁⟩⟩ := by
          cases hx₁; rfl
        have h2 : encode x₂ = ⟨ss, finj ⟨x₂, hx₂⟩⟩ := by
          cases hx₂; rfl
        rw [h1, h2, heq]
      have hcard_le : (Nat.card {x : Total // encodeSig x = ss} : ℝ) ≤
          (Nat.card (PlanFiber ss) : ℝ) := by
        exact_mod_cast Nat.card_le_card_of_injective finj hfinj
      have hplan_le := real_card_sigma_le _ hcont_bound
      have hxs_le := matchesPlan_card_le ω hω D m hD (planOf ss) hpsort
      have hc_nn : 0 ≤ (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ containmentExponent D (fun a => planLocalDim a (planOf ss)) :=
        mul_nonneg (mul_nonneg (pow_nonneg (lagrangianConstant_pos D).le _)
          (pow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hq_pos.le _)
      -- Apply the exponent identity and residual transfer at witness `(L₀, b₀)`.
      have hexp_id := plan_exp_identity ω m hD hpsort hmat₀
      have hres_eq := matchesPlan_residualSum ω D m hmat₀ hpsort
      have ht : ((Sidorenko.termsAfter K [] xs₀).map (Sidorenko.fee D m)).sum ≤
          2 * (m : ℤ) - D + 8 := Sidorenko.fee_bound D m (toOptionBasis ω h L₀ b₀)
            hSparse (placedActiveCount_toOptionBasis ω h L₀ b₀)
            (defect_pos_of_nondirect ω h hh hsupp L₀ b₀)
      rw [hres_eq] at ht
      have htr_real :
          (planChoiceExp D m (planOf ss) : ℝ) +
              containmentExponent D (fun a => planLocalDim a (planOf ss)) ≤
            -(D : ℝ) + C + 4 * (m : ℝ) := by
        have htrR := (Int.cast_le (R := ℝ)).mpr ht
        push_cast at htrR
        unfold C
        linarith only [hexp_id, htrR]
      calc
        (Nat.card {x : Total // encodeSig x = ss} : ℝ)
          ≤ (Nat.card (PlanFiber ss) : ℝ) := hcard_le
        _ ≤ (Nat.card {xs : List (Sidorenko.Entry E) // MatchesPlan ω (planOf ss) xs} : ℝ) *
              ((lagrangianConstant D) ^ 13 *
                (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
                (Fintype.card K : ℝ) ^
                  containmentExponent D (fun a => planLocalDim a (planOf ss))) := hplan_le
        _ ≤ (Fintype.card K : ℝ) ^ planChoiceExp D m (planOf ss) *
              ((lagrangianConstant D) ^ 13 *
                (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
                (Fintype.card K : ℝ) ^
                  containmentExponent D (fun a => planLocalDim a (planOf ss))) :=
            mul_le_mul_of_nonneg_right hxs_le hc_nn
        _ = (lagrangianConstant D) ^ 13 *
              (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
              (Fintype.card K : ℝ) ^
                ((planChoiceExp D m (planOf ss) : ℝ) +
                  containmentExponent D (fun a => planLocalDim a (planOf ss))) := by
            rw [← Real.rpow_natCast (Fintype.card K : ℝ), Real.rpow_add hq_pos]; ring
        _ ≤ (lagrangianConstant D) ^ 13 *
              (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
              (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq_ge1 htr_real)
              (mul_nonneg (pow_nonneg (lagrangianConstant_pos D).le _)
                (pow_nonneg (Nat.cast_nonneg _) _))
    · haveI : IsEmpty {x : Total // encodeSig x = ss} := not_nonempty_iff.mp hex
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (lagrangianConstant_pos D).le _)
        (pow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hq_pos.le _)
  -- Step 4: Sum over all `65^(2m)` signature traces and cancel `q^(4m) / 2^m`.
  have htotal_upper :
      (Nat.card Total : ℝ) ≤
        (65 : ℝ) ^ (2 * m) * (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) := by
    have he := Nat.card_congr (Equiv.sigmaFiberEquiv encodeSig)
    rw [← he]
    have hsum := real_card_sigma_le _ hfiber_bound
    have hcard_ss : (Nat.card (Fin es.length → StepSig) : ℝ) = (65 : ℝ) ^ (2 * m) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_stepSig, Fintype.card_fin, hes_len]
      push_cast; rfl
    rw [hcard_ss] at hsum
    linarith
  have hcombined := htotal_lower.trans htotal_upper
  have hq4m_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ (4 * m) := pow_pos hq_pos _
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hsplit : (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ) + 4 * (m : ℝ)) =
      (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) * (Fintype.card K : ℝ) ^ (4 * m) := by
    rw [Real.rpow_add hq_pos, ← Real.rpow_natCast (Fintype.card K : ℝ)]
    push_cast; rfl
  rw [hsplit] at hcombined
  have hdiv :
      (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
        (2 : ℝ) ^ m * (65 : ℝ) ^ (2 * m) * (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
    have hmul :
        (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ (4 * m) ≤
          ((2 : ℝ) ^ m * (65 : ℝ) ^ (2 * m) * (lagrangianConstant D) ^ 13 *
            (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
            (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ))) *
          (Fintype.card K : ℝ) ^ (4 * m) := by
      have := mul_le_mul_of_nonneg_right hcombined h2m_pos.le
      have hsimp :
          ((Nat.card (NonDirectPairProfile ω h) : ℝ) *
            ((Fintype.card K : ℝ) ^ (4 * m) / (2 : ℝ) ^ m)) * (2 : ℝ) ^ m =
          (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ (4 * m) := by
        field_simp
      rw [hsimp] at this
      linarith
    exact le_of_mul_le_mul_right hmul hq4m_pos
  have hconst_le : (2 : ℝ) ^ m * (65 : ℝ) ^ (2 * m) ≤ bridgeFactor := by
    unfold bridgeFactor
    have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 28 := pow_le_pow_right₀ (by norm_num) hm_le
    have h2 : (65 : ℝ) ^ (2 * m) ≤ (65 : ℝ) ^ 56 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul h1 h2 (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
  exact hdiv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le
      (pow_nonneg (lagrangianConstant_pos D).le _))
      (pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_nonneg hq_pos.le _))

/-- Trivial fallback for any `D ≤ C` (since `-(D : ℝ) + C ≥ 0`). -/
theorem nondirectPairProfile_card_bound_of_le (D : ℕ) (h : Fin 33 → ℕ)
    (C : ℤ) (hDC : (D : ℤ) ≤ C) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hsub : (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 := by
    have hinj := Nat.card_le_card_of_injective
      (fun L : NonDirectPairProfile ω h => L.val.val)
      (fun a b heq => Subtype.ext (Subtype.ext heq))
    rw [Nat.card_fun, Nat.card_fin] at hinj
    exact_mod_cast hinj
  have hcoef : (1 : ℝ) ≤ bridgeFactor * (lagrangianConstant D) ^ 13 := by
    have h1 := one_le_bridgeFactor
    have h2 : (1 : ℝ) ≤ (lagrangianConstant D) ^ 13 := one_le_pow₀ (one_le_lagrangianConstant D)
    nlinarith
  have hexp : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) :=
    Real.one_le_rpow hq_ge1 (by
      have : (D : ℝ) ≤ (C : ℝ) := by exact_mod_cast hDC
      linarith)
  calc
    (Nat.card (NonDirectPairProfile ω h) : ℝ)
      ≤ (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 := hsub
    _ = 1 * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * 1 := by ring
    _ ≤ bridgeFactor * (lagrangianConstant D) ^ 13 *
          (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
          (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg (Nat.cast_nonneg _) _))
          hexp (by norm_num)
          (mul_nonneg (le_trans (by norm_num) hcoef) (pow_nonneg (Nat.cast_nonneg _) _))


end MainBridge
end SidorenkoSpansBridge
