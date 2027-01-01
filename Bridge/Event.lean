/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Leaves

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
open Sidorenko Function

def good (G : Finset Pair) (S : Finset Point) (f : Point → Lag ω) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, edge v w ∈ allowed →
    ov (f v).val (f w) ≤ 2 ∧ (edge v w ∈ G → ov (f v).val (f w) = 2)

def low (D : ℕ) (S : Finset Point) (f : Point → Lag ω) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ov (f v).val (f w) ≤ cap D

theorem good_erase {G : Finset Pair} {S : Finset Point} {v : Point} {f : Point → Lag ω} {P : Lag ω}
    (h : good G S (update f v P)) : good G (S.erase v) f := by
  intro x hx y hy hxy
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hne',hy⟩ := Finset.mem_erase.mp hy
  simpa only [update_of_ne hne, update_of_ne hne'] using h x hx y hy hxy

theorem low_erase {D : ℕ} {S : Finset Point} {v : Point} {f : Point → Lag ω} {P : Lag ω}
    (h : low D S (update f v P)) : low D (S.erase v) f := by
  intro x hx y hy hxy
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hne',hy⟩ := Finset.mem_erase.mp hy
  simpa only [update_of_ne hne, update_of_ne hne'] using h x hx y hy hxy

theorem good_star {G : Finset Pair} (hG : ∀ e ∈ G, e ∈ allowed) {S : Finset Point}
    {v : Point} (hv : v ∈ S) {f : Point → Lag ω} {P : Lag ω}
    (h : good G S (update f v P)) : star P ((ports G S v).map f) := by
  intro M hM
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hM
  obtain ⟨hw,he⟩ := on_ports hw
  obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
  simpa only [update_self,update_of_ne hne] using (h v hv w hw (hG _ he)).2 he

theorem ready_list {D : ℕ} {G : Finset Pair} {S : Finset Point} {f : Point → Lag ω}
    (hg : good G S f) (hl : low D S f) (ls : List Point)
    (hd : ls.Nodup ∧ ls.length ≤ 3 ∧ tight ls) (hs : ∀ w ∈ ls, w ∈ S) :
    ready D (ls.map f) := by
  rcases ls with _|⟨v,_|⟨w,_|⟨z,_|⟨a,ls⟩⟩⟩⟩
  · trivial
  · trivial
  · exact hl v (hs v (by simp)) w (hs w (by simp)) (by simpa using hd.1)
  · have hn := hd.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    have hv := hs v (by simp)
    have hw := hs w (by simp)
    have hz := hs z (by simp)
    exact ⟨hl v hv w hw hn.1.1, hl v hv z hz hn.1.2,(hg w hw z hz hd.2.2).1⟩
  · have := hd.2.1
    simp at this; omega

def branch (D : ℕ) (G : Finset Pair) (S : Finset Point) (c : Option Pair)
    (f : Point → Lag ω) : Prop :=
  good G S f ∧ match c with
  | none => low D S f
  | some (x,y) => x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ cap D < ov (f x).val (f y)

def bill (D m : ℕ) := 2*m + min m (D-5)

theorem bill_leaf {D : ℕ} {G : Finset Pair} {S : Finset Point} {v : Point}
    (hv : (atSite G S v).card = 1) :
    bill D (live G S).card ≤ bill D (live G (S.erase v)).card + 3 := by
  have ht := trimmed G S v
  unfold bill
  unfold atSite at hv
  omega

theorem bill_port {D : ℕ} {G : Finset Pair} (hG : ∀ e ∈ G, e ∈ allowed)
    {S : Finset Point} {v : Point} (hv : v ∈ S) (hl : ∀ w ∈ S, rankV v ≤ rankV w)
    (hh : ∀ w ∈ S, (atSite G S w).card ≠ 1) :
    bill D (live G S).card ≤ bill D (live G (S.erase v)).card + saving D (ports G S v).length := by
  have h := trimmed_exact hG hv hl
  have ha := after_erase hG hh v
  have hp := (ports_tight G S v).2.1
  unfold bill saving
  split_ifs <;> omega

theorem bill_rare (D : ℕ) {G : Finset Pair} (hG : ∀ e ∈ G, e ∈ allowed)
    (S : Finset Point) (v : Point) (hh : ∀ w ∈ S, (atSite G S w).card ≠ 1) :
    bill D (live G S).card ≤ bill D (live G (S.erase v)).card + fine D := by
  have h := trimmed_le hG S v
  have ha := after_erase hG hh v
  unfold bill fine
  split <;> omega

end
end StarCount
