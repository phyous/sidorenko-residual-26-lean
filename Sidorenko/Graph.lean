/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.List.Basic

/- Modified January 1, 2027. Host pairs reordered. The proof sorts every support separately. -/
namespace Sidorenko

abbrev Point := Fin 13
abbrev Pair := Point × Point

def faces : List (List Point) := [
  [0,1,3], [0,1,9], [0,2,3], [0,2,9], [1,3,10], [1,7,10], [1,7,12],
  [1,9,12], [2,3,4], [2,4,9], [3,4,11], [3,10,11], [4,8,9], [4,8,11],
  [5,6,7], [5,6,11], [5,7,10], [5,10,11], [6,7,12], [6,8,11], [6,8,12], [8,9,12]]

def decodeCuts (ns : List Nat) : List (List Bool) :=
  ns.map fun n => [n.testBit 2, n.testBit 1, n.testBit 0]

/-- Table 1 of the staged manuscript, columns read left to right. -/
def cuts : List (List Bool) :=
  decodeCuts [0,2,1,6,1,0,4,6,5,4,7,5,5,3,0,6,2,7,1,2,3,7]

/-- The representation in the archived sequential count and v6 audit. -/
def archiveCuts : List (List Bool) :=
  decodeCuts [0,4,1,6,4,5,7,5,3,2,7,6,0,5,0,6,1,2,2,7,3,1]

def touches (a : Point) (e : Pair) : Bool := (a == e.1 || a == e.2)

def separationNumerator (labels : List (List Bool)) (e : Pair) : Nat :=
  match ((faces.zip labels).filter fun (f, _) => f.contains e.1 && f.contains e.2).map Prod.snd with
  | [s,t] => ((s.zip t).filter fun (a,b) => a != b).length
  | _ => 0

def sortedPairs : List Pair := (List.finRange 13).flatMap fun a =>
  (List.finRange 13).filterMap fun b => if a < b then some (a,b) else none

/-- Only these pairwise cut counts enter the residual support hypothesis. -/
theorem separation_eq : sortedPairs.map (separationNumerator cuts) =
    sortedPairs.map (separationNumerator archiveCuts) := by decide

/-- The host order before sorting the active support. -/
def allowed : List Pair := [
  (1,9), (3,11), (1,3), (1,7), (9,12), (8,9), (1,12),
  (10,11), (4,9), (6,11), (4,11), (1,10), (3,10), (8,11),
  (3,4), (0,9), (2,3), (0,3), (0,1), (2,9), (8,12),
  (6,8), (5,11), (6,7), (6,12), (7,10), (2,4), (5,7)]

theorem allowed_perm : allowed.Perm
    (sortedPairs.filter (fun e => separationNumerator cuts e == 1)) := by decide

theorem allowed_nodup : allowed.Nodup := by decide

theorem allowed_sorted : allowed.all (fun e => e.1 < e.2) = true := by decide

theorem allowed_member_sorted (e : Pair) (he : e ∈ allowed) : e.1 < e.2 :=
  of_decide_eq_true (List.all_eq_true.mp allowed_sorted e he)

theorem allowed_length : allowed.length = 28 := by decide

def degree (a : Point) : Nat := allowed.countP (touches a)

theorem degree_table : (List.finRange 13).map degree = [3,6,3,6,4,2,4,4,4,6,4,6,4] :=
  by decide

theorem edge_caps : (allowed.all fun (a,b) =>
    a < b && 2 * degree a + 2 * degree b - 1 ≤ 23) = true := by decide

end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
