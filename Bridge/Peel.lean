/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Rare
import Sidorenko.Graph

namespace StarCount
open Sidorenko

def rankV : Point → ℕ := ![6,8,10,9,11,0,2,1,3,12,4,5,7]

def near : Point → List Point := ![[9,3,1],[3,9],[9,4],[4,2],[9],[11,7],[11,12,8],
  [6,1,10],[11,9,12],[],[1,3,11],[3,4],[1,9]]

def edge (v w : Point) : Pair := (min v w,max v w)

def tight : List Point → Prop
  | [_,x,y] => edge x y ∈ allowed
  | _ => True

instance (l : List Point) : Decidable (tight l) := by
  unfold tight
  split <;> infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem audited : ∀ v : Point,
    (near v).Nodup ∧ (near v).length ≤ 3 ∧ v ∉ near v ∧ tight (near v) ∧
    degree v ≤ 6 ∧
    ∀ w : Point, rankV v ≤ rankV w → edge v w ∈ allowed → w ∈ near v := by
  decide

theorem edge_inc (v w : Point) : touches v (edge v w) = true := by
  rcases le_total v w with h|h
  · simp [edge,touches,min_eq_left h]
  · simp [edge,touches,max_eq_left h]

theorem edge_inj (v : Point) : Function.Injective (edge v) := by
  intro u w he
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  change min v u = min v w at ha
  change max v u = max v w at hb
  have hc := congrArg Fin.val ha
  have hd := congrArg Fin.val hb
  change min v.val u.val = min v.val w.val at hc
  change max v.val u.val = max v.val w.val at hd
  apply Fin.ext
  omega

def live (G : Finset Pair) (S : Finset Point) :=
  G.filter fun z => z.1 ∈ S ∧ z.2 ∈ S

def ports (G : Finset Pair) (S : Finset Point) (v : Point) : List Point :=
  (near v).filter fun w => decide (w ∈ S ∧ edge v w ∈ G)

theorem trimmed (G : Finset Pair) (S : Finset Point) (v : Point) :
    ((live G S).filter fun z => touches v z).card + (live G (S.erase v)).card =
      (live G S).card := by
  have h : live G (S.erase v) =
      (live G S).filter fun z => ¬ (touches v z = true) := by
    ext z
    simp [live,touches,ne_comm]
    tauto
  rw [h]
  exact Finset.card_filter_add_card_filter_not (s:=live G S) _

theorem trimmed_le {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    (S : Finset Point) (v : Point) :
    (live G S).card ≤ (live G (S.erase v)).card + 6 := by
  have hf : ((live G S).filter fun z => touches v z) ⊆
      (allowed.filter (touches v)).toFinset := by
    intro z hz
    obtain ⟨hM,hT⟩ := Finset.mem_filter.mp hz
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hG z (Finset.mem_filter.mp hM).1,hT⟩)
  have h := (Finset.card_le_card hf).trans (List.toFinset_card_le _)
  rw [← List.countP_eq_length_filter] at h
  have ht := h.trans (audited v).2.2.2.2.1
  have hd := trimmed G S v
  omega

theorem on_ports {G : Finset Pair} {S : Finset Point} {v w : Point}
    (hw : w ∈ ports G S v) : w ∈ S.erase v ∧ edge v w ∈ G := by
  obtain ⟨hn,h⟩ := List.mem_filter.mp hw
  obtain ⟨hs,hg⟩ := of_decide_eq_true h
  have hv : w ≠ v := by rintro rfl; exact (audited w).2.2.1 hn
  exact ⟨Finset.mem_erase.mpr ⟨hv,hs⟩,hg⟩

theorem ports_mem {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    {S : Finset Point} {v : Point} (hl : ∀ w ∈ S, rankV v ≤ rankV w)
    {w : Point} (hw : w ∈ S) (he : edge v w ∈ G) : w ∈ ports G S v := by
  exact List.mem_filter.mpr ⟨(audited v).2.2.2.2.2 w (hl w hw) (hG _ he),
    decide_eq_true ⟨hw,he⟩⟩

theorem trimmed_exact {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    {S : Finset Point} {v : Point} (hv : v ∈ S) (hl : ∀ w ∈ S, rankV v ≤ rankV w) :
    (ports G S v).length + (live G (S.erase v)).card = (live G S).card := by
  have ht : ((live G S).filter fun z => touches v z) =
      (ports G S v).toFinset.image (edge v) := by
    ext z
    rw [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hm,ht⟩
      obtain ⟨hg,h₁,h₂⟩ := Finset.mem_filter.mp hm
      have hd := allowed_member_sorted z (hG z hg)
      have he : edge z.1 z.2 = z := by simp [edge, min_eq_left hd.le,max_eq_right hd.le]
      have he' : edge z.2 z.1 = z := by simp [edge,min_eq_right hd.le,max_eq_left hd.le]
      simp only [touches,Bool.or_eq_true,beq_iff_eq] at ht
      rcases ht with h|h <;> subst v
      · exact ⟨z.2,List.mem_toFinset.mpr (ports_mem hG hl h₂ (he.symm ▸ hg)),he⟩
      · exact ⟨z.1,List.mem_toFinset.mpr (ports_mem hG hl h₁ (he'.symm ▸ hg)),he'⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hw,hg⟩ := on_ports (List.mem_toFinset.mp hw)
      have hs := (Finset.mem_erase.mp hw).2
      refine ⟨Finset.mem_filter.mpr ⟨hg,?_⟩,edge_inc v w⟩
      rcases le_total v w with h|h
      · simp [edge,min_eq_left h,max_eq_right h,hv,hs]
      · simp [edge,min_eq_right h,max_eq_left h,hv,hs]
  have hb := trimmed G S v
  have hd : (ports G S v).Nodup := (audited v).1.filter _
  rw [ht,Finset.card_image_of_injective _ (edge_inj v), List.toFinset_card_of_nodup hd] at hb
  exact hb

theorem ports_tight (G : Finset Pair) (S : Finset Point) (v : Point) :
    (ports G S v).Nodup ∧ (ports G S v).length ≤ 3 ∧ tight (ports G S v) := by
  have hh : (ports G S v).Sublist (near v) := List.filter_sublist
  have hl := (audited v).2.1
  refine ⟨(audited v).1.filter _, hh.length_le.trans hl,?_⟩
  by_cases he : (ports G S v).length = (near v).length
  · rw [hh.eq_of_length he]
    exact (audited v).2.2.2.1
  have hs : (ports G S v).length ≤ 2 := by have := hh.length_le; omega
  generalize ports G S v = l at hs ⊢
  unfold tight
  split
  · simp at hs
  · trivial

end StarCount
