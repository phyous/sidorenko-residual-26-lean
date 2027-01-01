/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Sidorenko.Sequence

namespace Sidorenko
open List

/-- Keep the option of a terminal orthogonal-complement cap in the generic
counting code, but the sparse-regime proof needs no such cap. -/
def terminal (_D _m : Nat) (_e : Pair) : Bool := false
def twiceRev (es : List Pair) := es.reverse.flatMap (fun e => [e,e])
def same (e : Pair) (ls : List Pair) := (ls.map (own e)).sum
def hit (e f : Pair) := incident e.1 f + incident e.2 f
def overlap (e : Pair) (ls : List Pair) := (ls.map (fun f => hit e f - 1)).sum
def load (e : Pair) (ls : List Pair) := (ls.map (hit e)).sum

def checkAt (later : List Pair) (e : Pair) (base : List Pair) : Bool :=
  decide (load e base + (later.map (incident e.1)).sum ≤ 16) &&
  decide (load e base + (later.map (incident e.2)).sum ≤ 16) &&
  decide (load e base + overlap e later ≤ 18) &&
  decide (overlap e base + overlap e later ≤ 1)

theorem load_le (e : Pair) (ls : List Pair) : load e ls ≤ ls.length + overlap e ls := by
  unfold load overlap
  induction ls with
  | nil => simp
  | cons f ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem load_eq (e : Pair) (ls : List Pair) :
    load e ls = (ls.map (incident e.1)).sum + (ls.map (incident e.2)).sum := by
  exact map_sum_add ls (incident e.1) (incident e.2)

def checkOrder (later : List Pair) : List Pair → Bool
| [] => true
| e::base => checkAt later e base && checkOrder (e::later) base

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem fullOrder : checkOrder [] (twiceRev allowed) = true := by decide

theorem checkAt_of_split (a b c : List Pair) (e : Pair)
    (h : checkOrder a (b ++ e::c) = true) :
    checkAt (b.reverse ++ a) e c = true := by
  induction b generalizing a with
  | nil =>
    rw [nil_append, checkOrder, Bool.and_eq_true] at h
    simpa using h.1
  | cons f b ih =>
    rw [cons_append, checkOrder, Bool.and_eq_true] at h
    simpa using ih (f::a) h.2

theorem checkAt_sub {a b A B : List Pair} {e : Pair}
    (ha : a <+ A) (hb : b <+ B) (h : checkAt A e B = true) :
    checkAt a e b = true := by
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have h1 := (ha.map (incident e.1)).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h2 := (ha.map (incident e.2)).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h3 : load e b ≤ load e B := (hb.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h4 : overlap e b ≤ overlap e B := (hb.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h5 : overlap e a ≤ overlap e A := (ha.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

variable {V : Type*}

theorem placed_sub (basis : Pair → Option (V × V)) :
    (placed basis).map Prod.fst <+ twiceRev allowed := by
  unfold placed twiceRev
  rw [map_reverse]
  suffices ∀ es : List Pair,
      ((es.flatMap (pairSlots basis)).map Prod.fst).reverse <+
        es.reverse.flatMap (fun e => [e,e]) from this allowed
  intro es
  induction es with
  | nil => exact Sublist.slnil
  | cons e es ih =>
    rw [flatMap_cons, map_append, reverse_append, reverse_cons, flatMap_append]
    apply ih.append
    cases h : basis e with
    | none => simp [pairSlots, h]
    | some pair => simp [pairSlots, h]

theorem slotCheck (basis : Pair → Option (V × V))
    (later base : List (Entry V)) (e : Pair) (x : V)
    (h : later ++ (e,x)::base = placed basis) :
    checkAt (later.map Prod.fst).reverse e (base.map Prod.fst) = true := by
  have hc := placed_sub basis
  rw [←h, map_append, map_cons] at hc
  obtain ⟨A,B,hAB,hA,hB⟩ := append_sublist_iff.mp hc
  obtain ⟨Q,R,hQR,hQ,hR⟩ := cons_sublist_iff.mp hB
  obtain ⟨P,T,hPT⟩ := append_of_mem hQ
  have hf := fullOrder
  rw [hAB,hQR,hPT,append_assoc,cons_append,←append_assoc] at hf
  have hg := checkAt_of_split [] (A++P) (T++R) e hf
  rw [append_nil] at hg
  exact checkAt_sub (sublist_append_of_sublist_left hA).reverse
    (sublist_append_of_sublist_right hR) hg

/- Active-count facts from Petersen, ResidualBridge.lean (Apache-2.0). -/
/-- Number of allowed pairs for which the input contains a selected basis. -/
def placedActiveCount (basis : Pair → Option (V × V)) : Nat :=
  allowed.countP fun e => (basis e).isSome

theorem placed_length_eq_activeCount (basis : Pair → Option (V × V)) :
    (placed basis).length = 2 * placedActiveCount basis := by
  have hflat (es : List Pair) :
      (es.flatMap (pairSlots basis)).length =
        2 * es.countP (fun e => (basis e).isSome) := by
    induction es with
    | nil => simp
    | cons e es ih =>
      cases hb : basis e <;>
        simp [List.flatMap_cons, pairSlots, hb, List.countP_cons, ih, Nat.mul_add]
  unfold placedActiveCount placed
  rw [List.length_reverse, hflat]
end Sidorenko
