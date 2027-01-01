/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Fiber

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
open Sidorenko Function
variable [Fintype K] [Fintype E] [Fintype (Lag ω)]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Nat.card (Lag ω) : ℝ)

def graphPrice (ω : LinearMap.BilinForm K E) (D : ℕ) (G : Finset Pair) (S : Finset Point) : ℝ :=
  (170 * factor D)^S.card * (Nat.card (Lag ω) : ℝ)^13 * q^(-(bill D (live G S).card : ℝ))

def unitPrice (ω : LinearMap.BilinForm K E) (D : ℕ) (G : Finset Pair) (S : Finset Point) : ℝ :=
  factor D * (170 * factor D)^(S.card-1) * (Nat.card (Lag ω) : ℝ)^13 * q^(-(bill D (live G S).card : ℝ))

theorem one_delete {D d : ℕ} (ha : ω.IsAlt)
    {G : Finset Pair} {S : Finset Point} {v : Point} (hv : v ∈ S)
    (hb : bill D (live G S).card ≤ bill D (live G (S.erase v)).card + d)
    (hi : (∑ f : Point → Lag ω, ind (good G (S.erase v) f)) ≤ graphPrice ω D G (S.erase v))
    (V : (Point → Lag ω) → Prop)
    (hf : ∀ f : Point → Lag ω, (∑ P : Lag ω, ind (V (update f v P))) ≤
        ind (good G (S.erase v) f) * (factor D * N * q ^ (-(d : ℝ)))) :
    (∑ f : Point → Lag ω, ind (V f)) ≤ unitPrice ω D G S := by
  have hn : 0 < N := by exact_mod_cast symplecticLagrangian_card_pos ω ha
  have ht := factor_pos D
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hf f)
  rw [fiber_sum v (fun f => ind (V f)), ← Finset.sum_mul] at h1
  apply le_of_mul_le_mul_left _ hn
  refine h1.trans ((mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_)
  unfold graphPrice unitPrice
  rw [Finset.card_erase_of_mem hv]
  let r := (170*factor D)^(S.card-1)
  let z := (-(bill D (live G (S.erase v)).card : ℝ))
  have he : z + (-(d:ℝ)) ≤ -(bill D (live G S).card : ℝ) := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hb
    rw [Nat.cast_add] at h
    unfold z
    linarith
  have hx := Real.rpow_le_rpow_of_exponent_le (q_one K) he
  rw [Real.rpow_add (q_pos K)] at hx
  have hy := mul_le_mul_of_nonneg_left hx
    (show (0:ℝ) ≤ N * (factor D * r * N^13) by unfold r; positivity)
  unfold r z at hy
  linarith only [hy]

def casesList : List (Option Pair) := none::((Finset.univ : Finset Pair).toList.map some)

theorem casesList_length : casesList.length = 170 := by
  simp [casesList, Finset.card_univ, Pair,Point]

theorem graph_bound {D : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E) (hd : 5 ≤ D)
    {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    (S : Finset Point) :
    (∑ f : Point → Lag ω, ind (good G S f)) ≤ graphPrice ω D G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hf := factor_pos D
    by_cases hs : S.Nonempty
    · by_cases hnl : ∀ w ∈ S, (atSite G S w).card ≠ 1
      case neg =>
        push Not at hnl
        obtain ⟨v,hv,hleaf⟩ := hnl
        have ht := one_delete ha hv (bill_leaf hleaf) (ih _ (Finset.erase_ssubset hv))
          (good G S) (leaf_fiber h2 ha hn hD hd hG hv hleaf)
        apply ht.trans
        unfold unitPrice graphPrice
        have hs' := Finset.card_pos.mpr hs
        rw [show (170 * factor D)^S.card = (170 * factor D)^(S.card-1) * (170 * factor D) by
          rw [← pow_succ,Nat.sub_add_cancel hs']]
        have : 0 ≤ factor D * (170 * factor D)^(S.card-1) * N^13 *
            q^(-(bill D (live G S).card : ℝ)) := by positivity
        linarith only [this]
      have hc (c : Option Pair) :
          (∑ f : Point → Lag ω, ind (branch D G S c f)) ≤ unitPrice ω D G S := by
        cases c with
        | none =>
          obtain ⟨v,hv,hvl⟩ := Finset.exists_min_image S rankV hs
          exact one_delete ha hv (bill_port hG hv hvl hnl) (ih _ (Finset.erase_ssubset hv))
            (branch D G S none) (low_fiber h2 ha hn hD hd hG hv)
        | some z =>
          obtain ⟨v,w⟩ := z
          by_cases hv : v ∈ S
          · exact one_delete ha hv (bill_rare D hG S v hnl) (ih _ (Finset.erase_ssubset hv))
              (branch D G S (some (v,w))) (high_fiber h2 ha hn hD hd G S v w)
          · simp only [branch,hv,false_and,and_false,ind,↓reduceIte,Finset.sum_const_zero]
            unfold unitPrice
            positivity
      have hw (f : Point → Lag ω) : ind (good G S f) ≤ 0 ∨
          ∃ c ∈ casesList, ind (good G S f) ≤ ind (branch D G S c f) := by
        by_cases hg : good G S f
        · right
          by_cases hl : low D S f
          · exact ⟨none,List.mem_cons_self .., by simp [ind,branch,hg,hl]⟩
          unfold low at hl
          push Not at hl
          obtain ⟨v,hv,w,hw,hne,ht⟩ := hl
          exact ⟨some (v,w), by simp [casesList], by simp [ind,branch,hg,hv,hw,hne,ht]⟩
        · left; simp [ind,hg]
      have ht := cover_sum (fun f => ind (good G S f)) casesList
        (fun c f => ind (branch D G S c f)) (unitPrice ω D G S)
        (fun _ _ _ => ind_nonneg _) (fun c _ => hc c) hw
      apply ht.trans_eq
      rw [casesList_length,unitPrice,graphPrice]
      have hs' := Finset.card_pos.mpr hs
      rw [show (170 * factor D)^S.card = (170 * factor D)^(S.card-1) * (170 * factor D) by
        rw [← pow_succ,Nat.sub_add_cancel hs']]
      push_cast
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp [good,graphPrice,live,ind,bill,Nat.card_eq_fintype_card,Fintype.card_fun,Point]

end
end StarCount
