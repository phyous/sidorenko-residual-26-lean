/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Sidorenko.Sequence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace Sidorenko
open List

theorem deg_append (P Q : List Pair) (v : Point) :
    deg (P++Q) v = deg P v + deg Q v := by simp [deg]

theorem deg_cons (e : Pair) (P : List Pair) (v : Point) :
    deg (e::P) v = deg P v + incident v e := by simp [deg,incident,countP_cons]

theorem deg_set {P : List Pair} (hp : P.Nodup) (v : Point) :
    deg P v = (P.toFinset.filter fun f => touches v f).card := by
  have h : P.toFinset.filter (fun f => touches v f) = (P.filter (touches v)).toFinset := by
    ext
    simp
  rw [h, List.toFinset_card_of_nodup (hp.filter _),deg,countP_eq_length_filter]

theorem deg_le {P Q : List Pair} (hp : P.Nodup) (hq : Q.Nodup) (hs : P ⊆ Q) (v : Point) :
    deg P v ≤ deg Q v := by
  rw [deg_set hp,deg_set hq]
  apply Finset.card_le_card
  intro e he
  obtain ⟨hf,ht⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hf)),ht⟩

theorem deg_six {P : List Pair} (hp : P.Nodup) (hs : P ⊆ allowed) (v : Point) :
    deg P v ≤ 6 := by
  exact (deg_le hp allowed_nodup hs v).trans
    ((show ∀ a : Point, degree a ≤ 6 by decide) v)

theorem handshake {P : List Pair} (hs : P ⊆ allowed) :
    ∑ a : Point, deg P a = 2*P.length := by
  induction P with
  | nil => simp [deg]
  | cons f es ih =>
    have h := allowed_member_sorted f (hs (mem_cons_self ..))
    specialize ih (fun e he => hs (mem_cons_of_mem f he))
    simp only [deg_cons, Finset.sum_add_distrib, ih, ← incident_endpoint_count _ _ h.ne]
    simp
    omega

def acleq (x y : Point) : Pair := (min x y,max x y)

theorem unique_pair {v w : Point} {e : Pair} (hne : v ≠ w) (hs : e ∈ allowed)
    (hv : touches v e) (hw : touches w e) : acleq v w = e := by
  have he := allowed_member_sorted _ hs
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · contradiction
  · simp [acleq,min_eq_left he.le,max_eq_right he.le]
  · simp [acleq,min_eq_right he.le,max_eq_left he.le]
  · contradiction

theorem two_degrees {P : List Pair} (hp : P.Nodup) (hs : P ⊆ allowed)
    {v w : Point} (hne : v ≠ w) :
    deg P v + deg P w ≤ P.length + (if acleq v w ∈ P then 1 else 0) := by
  let A := P.toFinset.filter fun e => touches v e
  let B := P.toFinset.filter fun e => touches w e
  have hu : (A ∪ B).card ≤ P.length := by
    rw [← List.toFinset_card_of_nodup hp]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hi : (A ∩ B).card ≤ (if acleq v w ∈ P then 1 else 0) := by
    have hsub : A ∩ B ⊆ ({acleq v w} : Finset Pair) ∩ P.toFinset := by
      intro e he
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp he
      obtain ⟨hf,hv⟩ := Finset.mem_filter.mp ha
      have h := unique_pair hne (hs (List.mem_toFinset.mp hf)) hv (Finset.mem_filter.mp hb).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_singleton.mpr h.symm,hf⟩
    apply (Finset.card_le_card hsub).trans
    by_cases ht : acleq v w ∈ P <;> simp [ht]
  rw [deg_set hp,deg_set hp,← Finset.card_union_add_card_inter]
  exact Nat.add_le_add hu hi

def across (v : Point) (e : Pair) : Point := if e.1 = v then e.2 else e.1

theorem across_info {v : Point} {e : Pair} (h : touches v e) (he : e ∈ allowed)
    (P : List Pair) :
    v ≠ across v e ∧ acleq v (across v e) = e ∧
       score P e = deg P v + deg P (across v e) := by
  have hs := allowed_member_sorted _ he
  simp only [touches,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|rfl
  · simp [across,score,acleq,min_eq_left hs.le,max_eq_right hs.le,hs.ne]
  · simp [across,score,acleq,min_eq_right hs.le,max_eq_left hs.le,hs.ne,hs.ne',Nat.add_comm]

theorem single_trade {x y m : Nat}
    (hpos : 1 ≤ x) (hx : x ≤ 6) (hy : y ≤ 6) (hm : x ≤ m)
    (h₂ : 2 ≤ y → 2*x ≤ m+1) (h₃ : y*x+y ≤ 2*m) :
    2*x + 2*y ≤ m + 8 := by
  have h : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega


/-- For a potential single, all neighbors seen through the current edge
have at least the current opposite degree. -/
theorem single_limit {P G : List Pair} (hp : P.Nodup) (hg : G.Nodup)
    (hs : P ⊆ G) (ha : G ⊆ allowed) (u v : Point)
    (hu : 1 ≤ deg G u)
    (ht : ∀ f ∈ P, deg G u + deg G v ≤ score G f) :
    2 * deg G u + 2 * deg P v ≤ G.length + 8 := by
  let A := P.toFinset.filter fun e => touches v e
  let Y := A.image (across v)
  have hinfo (e : Pair) (he : e ∈ A) :
      v ≠ across v e ∧ acleq v (across v e) = e ∧ deg G u ≤ deg G (across v e) := by
    obtain ⟨hf,hv⟩ := Finset.mem_filter.mp he
    have hp' := List.mem_toFinset.mp hf
    obtain ⟨h₁,h₂,h₃⟩ := across_info hv (ha (hs hp')) G
    exact ⟨h₁,h₂,by have := ht e hp'; omega⟩
  have hinj : Set.InjOn (across v) (A : Set Pair) := by
    intro e he f hf hh
    rw [← (hinfo e he).2.1, ← (hinfo f hf).2.1, hh]
  have hy : Y.card = deg P v :=
    (Finset.card_image_of_injOn hinj).trans (deg_set hp v).symm
  have hs' (w : Point) (hw : w ∈ Y) : v ≠ w ∧ deg G u ≤ deg G w := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(hinfo e he).1,(hinfo e he).2.2⟩
  have h₀ := deg_le hp hg hs v
  apply single_trade hu (deg_six hg ha u) (deg_six hp (Subset.trans hs ha) v)
    countP_le_length
  · intro hb
    obtain ⟨a,ha',b,hb',hn⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
    have hxa := (hs' _ ha').2
    have hxb := (hs' _ hb').2
    have hn' := two_degrees hg ha hn
    split at hn' <;> omega
  · have hy' : v ∉ Y := fun hv => (hs' _ hv).1 rfl
    have hbig := Finset.sum_le_sum_of_subset
      (show insert v Y ⊆ (Finset.univ : Finset Point) from Finset.subset_univ _)
      (f := deg G)
    rw [Finset.sum_insert hy',handshake ha] at hbig
    have hlo := Finset.sum_le_sum (s:=Y) (fun w hw => (hs' w hw).2)
    rw [Finset.sum_const, smul_eq_mul,hy] at hlo
    omega

def peelEdges : List Pair := [
    (5,7),(5,11),(7,10),(6,7),(1,7),(6,8),(6,12),(6,11),(8,12),(8,11),
    (8,9),(10,11),(4,11),(2,4),(3,11),(4,9),(3,4),(2,9),(2,3),(0,3),
    (0,9),(3,10),(0,1),(9,12),(1,10),(1,12),(1,9),(1,3)]

def inspect : List Pair → Bool
  | [] => true
  | e::es => decide (score (e::es) e ≤ 7) && inspect es

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem peel_ok : inspect peelEdges ∧ peelEdges.Perm allowed := by decide

theorem small_score {P : List Pair} (hp : P.Nodup) (hn : P ≠ []) (ha : P ⊆ allowed) :
    ∃ e ∈ P, score P e ≤ 7 := by
  have hc := peel_ok
  suffices ∀ Q : List Pair, Q.Nodup → inspect Q → P ⊆ Q → ∃ e ∈ P, score P e ≤ 7 from
    this peelEdges (hc.2.symm.nodup allowed_nodup) hc.1 (Subset.trans ha hc.2.symm.subset)
  intro Q
  induction Q with
  | nil => simp [hn]
  | cons e Q ih =>
    intro hq hi hs
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at hi
    by_cases h : e ∈ P
    · exact ⟨e,h,(Nat.add_le_add (deg_le hp hq hs _) (deg_le hp hq hs _)).trans hi.1⟩
    refine ih (List.nodup_cons.mp hq).2 hi.2 ?_
    intro f hf
    rcases List.mem_cons.mp (hs hf) with rfl|h'
    · contradiction
    exact h'

theorem double_limit {P Q : List Pair} (hg : (P++Q).Nodup) (hn : P ≠ [])
    (ha : P++Q ⊆ allowed) {s : Nat} (ht : ∀ f ∈ P, s ≤ score (P++Q) f) :
    s ≤ 7 + Q.length := by
  obtain ⟨hp,hq,hd⟩ := List.nodup_append.mp hg
  have ha' : P ⊆ allowed := fun _ h => ha (mem_append_left _ h)
  obtain ⟨e,he,hsmall⟩ := small_score hp hn ha'
  have ho := allowed_member_sorted e (ha' he)
  have ht' := ht e he
  have hQ : acleq e.1 e.2 ∉ Q := by
    simp [acleq,min_eq_left ho.le,max_eq_right ho.le,show e ∉ Q from fun hq => hd e he e hq rfl]
  have hb := two_degrees hq (fun _ h => ha (mem_append_right _ h)) ho.ne
  rw [ite_eq_right hQ] at hb
  simp only [score,deg_append] at hsmall ht'
  omega

end Sidorenko
