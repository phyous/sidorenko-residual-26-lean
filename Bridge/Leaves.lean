/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Peel

namespace StarCount
open Sidorenko

def atSite (G : Finset Pair) (S : Finset Point) (v : Point) :=
   (live G S).filter fun e => touches v e

def other (v : Point) (e : Pair) := if e.1 = v then e.2 else e.1

theorem at_info {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    {S : Finset Point} {v : Point} {e : Pair} (he : e ∈ atSite G S v) :
    v ∈ S ∧ other v e ∈ S.erase v ∧ edge v (other v e) = e ∧ e ∈ G ∧
       e ∈ atSite G S (other v e) := by
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp he
  obtain ⟨hg,h₁,h₂⟩ := Finset.mem_filter.mp hs
  have hn := allowed_member_sorted e (hG _ hg)
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at ht
  rcases ht with ht|ht <;> subst v
  · refine ⟨h₁,?_,?_,hg,Finset.mem_filter.mpr ⟨hs,?_⟩⟩
    · simp [other,hn.ne',h₂]
    · simp [edge,other,min_eq_left hn.le,max_eq_right hn.le]
    · simp [touches,other]
  · refine ⟨h₂,?_,?_,hg,Finset.mem_filter.mpr ⟨hs,?_⟩⟩
    · simp [other,hn.ne,h₁]
    · simp [edge,other,hn.ne,min_eq_right hn.le,max_eq_left hn.le]
    · simp [touches,other,hn.ne]

/-- In the absence of leaves the remaining edges cover every neighbor,
so every deletion of d edges leaves at least d/2 others. -/
theorem after_erase {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    {S : Finset Point} (h : ∀ w ∈ S, (atSite G S w).card ≠ 1)
    (v : Point) : (live G S).card ≤ 3 * (live G (S.erase v)).card := by
  let T := live G (S.erase v)
  let ends := (T.image Prod.fst) ∪ (T.image Prod.snd)
  have hinj : Set.InjOn (other v) (atSite G S v : Set Pair) := by
    intro e he f hf hh
    rw [← (at_info hG he).2.2.1, ← (at_info hG hf).2.2.1, hh]
  have hsubset : (atSite G S v).image (other v) ⊆ ends := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_,hw,he',_,hw'⟩ := at_info hG he
    let w := other v e
    have hle : 0 < (atSite G S w).card := Finset.card_pos.mpr ⟨e,hw'⟩
    have hne := h w (Finset.mem_erase.mp hw).2
    have htwo : 1 < (atSite G S w).card := by omega
    obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < ((atSite G S w).erase e).card by
      rw [Finset.card_erase_of_mem hw']; exact Nat.sub_pos_of_lt htwo)
    obtain ⟨heq,hf⟩ := Finset.mem_erase.mp hf
    obtain ⟨_,_,hf',hg,_⟩ := at_info hG hf
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hf
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hs
    have hneq : other w f ≠ v := by
      intro hbad
      rw [hbad] at hf'
      have hcomm : edge w v = edge v w := by simp [edge,min_comm,max_comm]
      exact heq (hf'.symm.trans (hcomm.trans he'))
    have hn := (Finset.mem_erase.mp hw).1
    change w ≠ v at hn
    simp only [touches,Bool.or_eq_true,beq_iff_eq] at ht
    have hft : f ∈ T := by
      refine Finset.mem_filter.mpr ⟨hg,Finset.mem_erase.mpr ⟨?_,h₁⟩,Finset.mem_erase.mpr ⟨?_,h₂⟩⟩
      all_goals unfold other at hneq; split at hneq <;> grind
    change w ∈ ends
    rcases ht with hh|hh
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hft,hh.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hft,hh.symm⟩)
  have hc : (atSite G S v).card ≤ T.card + T.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsubset).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  unfold T at hc
  rw [← trimmed G S v]
  unfold atSite at hc
  omega

end StarCount
