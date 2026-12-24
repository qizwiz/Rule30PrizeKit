module

public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# A second-level certificate of evasiveness for the Rule 30 center cell, and its repeatable form

Every decision tree that computes the center cell `evol · n 0` from the `2 n + 1` cells `x (-n), …, x n` of its
cone has depth `2 n` or `2 n + 1`, and the depth is `2 n + 1` whenever the signed top Fourier coefficient
`rule30Delta n` is not zero (`Rule30AlgebraicDegree`). `Rule30EvasivenessCertificate` shows that when
`rule30Delta n = 0` all six faces of `x (-n)`, `x (n - 1)` and `x n` have signed sum `0`, so a certificate
(`Cert`) for such an `n` needs a second level. This module gives that second level, for general `n`. It
evaluates nothing at a particular `n`.

* **The rescue** (`rescue`, `rescue_evasive`). Let `n ≥ 2`. Suppose that (i) the signed sum over the cells
  `x (-n), …, x (n - 2)`, with `x (n - 1)` and `x n` white, is not zero, and (ii) for every interior cell
  `-n < k < n - 1`, the signed sum over the rest of the cone, with `x k` black, is not zero. Then the full cone
  has a certificate, so every decision tree computing `evol · n 0` has depth at least `2 n + 1`. There is no
  hypothesis on `rule30Delta n`.
* **The reduction** (`evasive_of_delta_or_rescue`). If every `n ≥ 2` has `rule30Delta n ≠ 0` or the two
  conditions of the rescue, then `evol · t 0` is evasive for every `t`: every decision tree computing it has
  depth at least `2 t + 1`.
* **The repeatable form** (`repeat_rescue`, `repeat_rescue_sum`, `repeat_rescue_cone`,
  `repeat_rescue_evasive`). The same argument on any subcube: any base `B` and any duplicate-free list `V` of
  summed cells that holds `-n`, `n - 1`, `n` and at least one other cell. The two hypotheses may be
  certificates of any depth, not only nonzero sums, so the rescue can be applied again inside a deeper
  certificate. Hypothesis (ii) is then asked at the three positions where it is used (`Faces`): with nothing
  read, with `x (n - 1)` read white, and with `x n` read white. A nonzero signed sum gives all three
  (`faces_of_sum`), so `rescue` is the case `B` white, `V` the cone, `x k` black.
* **The left corner** (`cert_corner`). Fixing `x (-n)` to either color keeps any certificate on a list that
  holds `-n`, as long as another cell is left. The cell is `x (-n)` XOR a function of the other cells
  (`corner_flip`), so the two faces of `x (-n)` have opposite signed sums (`corner_halving`), at every level
  of the certificate.

Method. The adversary answers `x (-n)`, `x (n - 1)` and `x n` white, and an interior cell with a color that
keeps a certificate. A position is then fixed by which of the three edge cells have been read. While a right
edge cell is unread, the interior faces at the position come from the hypothesis by `cert_corner` and, for a
right edge cell read white, from the third or second part of `Faces`. When both right edge cells have been
read, the position is hypothesis (i), with `x (-n)` fixed by `cert_corner` if it was read. The signed sum does
not depend on the order of the summed cells (`signedSubcubeSum_perm`), so a certificate moves to any list with
the same cells (`cert_perm`). The drops `drop_right_corner` and `drop_second_right` are identities of signed
sums: they move a nonzero sum across a right edge read (`faces_of_sum`), but not a deeper certificate. No
certificate-level transfer across the right edge is proved here, which is why `Faces` has three parts.

New here: a second-level certificate for general `n`, of the kind `Rule30EvasivenessCertificate` says a zero top term needs, its
repeatable form for any base and subcube, the left-corner transfer for certificates of any depth, and the
reduction of evasiveness at every `t` to the two signed-sum conditions at the `n` with `rule30Delta n = 0`.
Whether those conditions hold at a given `n` is not evaluated here.

Prior work. The certificates `Cert`, `cert_depth`, `evasive_of_cert` and `cert_base`, the left-corner
identities `corner_flip` and `corner_halving`, and the right-corner drops `drop_right_corner` and
`drop_second_right` are from `Rule30EvasivenessCertificate` (Trevor Cappallo with Claude). The drops rest on
the eastern OR-collapse of G.P.J.W. Quint (`Rule30ConeNoiseStability`, with Gemini), and the signed-sum
criterion is the parity argument of Rivest and Vuillemin (Theor. Comput. Sci. 3 (1976) 371–384), in the kit
through `Rule30AlgebraicDegree` (G.P.J.W. Quint with Gemini).

An earlier pull request to the kit, #622 (Trevor Cappallo with Claude, not merged), certified `n = 14` by a
second level built by computation: every answer white, 26 nonzero faces, and the two silent faces `x 13` and `x 14`
split once more. The certificate here is a different second level, proved for every `n`, with nothing evaluated.

Contributed by Jonathan Hill with Claude (Anthropic).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EvasivenessRescue
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30LinearComplexity
open Ruliology.CellularAutomata.Rule30AlgebraicDegree
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-! ### 1. The order of the summed cells -/

private theorem distinct_nodup {l : List Int} (h : DistinctList l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hx _ ih => exact List.nodup_cons.mpr ⟨hx, ih⟩

private theorem nodup_distinct : ∀ {l : List Int}, l.Nodup → DistinctList l
  | [], _ => .nil
  | _ :: _, h => .cons (List.nodup_cons.mp h).1 (nodup_distinct (List.nodup_cons.mp h).2)

/-- The signed sum does not depend on the order of the summed cells. -/
theorem signedSubcubeSum_perm (f : (Int → Bool) → Bool) {l l' : List Int} (p : l.Perm l') :
    ∀ base : Int → Bool, signedSubcubeSum base l f = signedSubcubeSum base l' f := by
  induction p with
  | nil => intro _; rfl
  | cons x _ ih => intro b; simp only [signedSubcubeSum, ih]
  | swap x y l =>
    intro b
    by_cases hxy : x = y
    · subst hxy; rfl
    · simp only [signedSubcubeSum]
      rw [setCell_comm' b false false (Ne.symm hxy), setCell_comm' b false true (Ne.symm hxy),
        setCell_comm' b true false (Ne.symm hxy), setCell_comm' b true true (Ne.symm hxy)]
      omega
  | trans _ _ ih1 ih2 => intro b; rw [ih1, ih2]

private theorem perm_of_mem {l l' : List Int} (h1 : DistinctList l) (h2 : DistinctList l')
    (h : ∀ q, q ∈ l ↔ q ∈ l') : l.Perm l' :=
  (List.perm_ext_iff_of_nodup (distinct_nodup h1) (distinct_nodup h2)).mpr h

private theorem cert_distinct (f : (Int → Bool) → Bool) {b : Int → Bool} {L : List Int}
    (hc : Cert f b L) : DistinctList L := by
  cases hc with
  | sum hd _ => exact hd
  | split _ hd _ _ => exact hd

/-- A certificate moves to any reordering of the summed cells. -/
theorem cert_perm (f : (Int → Bool) → Bool) {b : Int → Bool} {L : List Int} (hc : Cert f b L) :
    ∀ {L' : List Int}, L.Perm L' → Cert f b L' := by
  induction hc with
  | @sum base vars hd hs =>
    intro L' p
    exact .sum (nodup_distinct (p.nodup_iff.mp (distinct_nodup hd)))
      (by rw [← signedSubcubeSum_perm f p]; exact hs)
  | @split base vars choose hd hlen _ ih =>
    intro L' p
    refine .split choose (nodup_distinct (p.nodup_iff.mp (distinct_nodup hd)))
      (by rw [← p.length_eq]; exact hlen) ?_
    intro v hv
    exact ih v (p.mem_iff.mpr hv) (p.erase v)

/-- A certificate moves to any duplicate-free list with the same cells. -/
private theorem cert_mem (f : (Int → Bool) → Bool) {b : Int → Bool} {L L' : List Int}
    (hc : Cert f b L) (hd : DistinctList L') (h : ∀ q, q ∈ L ↔ q ∈ L') : Cert f b L' :=
  cert_perm f hc (perm_of_mem (cert_distinct f hc) hd h)

private theorem cert_short (f : (Int → Bool) → Bool) {b : Int → Bool} {L : List Int}
    (hc : Cert f b L) (h : L.length < 2) : signedSubcubeSum b L f ≠ 0 := by
  cases hc with
  | sum _ hs => exact hs
  | split _ _ hlen _ => omega

/-! ### 2. The left corner: any certificate survives fixing `x (-n)` -/

private theorem xor_neg (n : Nat) (b : Int → Bool) (L : List Int) (hn : -(n : Int) ∉ L)
    (hL : L ≠ []) :
    signedSubcubeSum (setCell b (-(n : Int)) true) L (fun x => evol x n 0) =
      - signedSubcubeSum (setCell b (-(n : Int)) false) L (fun x => evol x n 0) := by
  have h := corner_halving n b L hn hL
  rw [sss_cons] at h
  omega

private theorem xor_ne (n : Nat) (b : Int → Bool) (L : List Int) (hn : -(n : Int) ∉ L)
    (hL : L ≠ []) {c : Bool}
    (h : signedSubcubeSum (setCell b (-(n : Int)) c) L (fun x => evol x n 0) ≠ 0)
    (a : Bool) : signedSubcubeSum (setCell b (-(n : Int)) a) L (fun x => evol x n 0) ≠ 0 := by
  have e := xor_neg n b L hn hL
  cases a <;> cases c <;> omega

/-- **Left-corner transfer.** A certificate on a list that holds the left corner `-n` gives a
certificate on the list without it, for either color of `x (-n)`, as long as another cell is left. -/
theorem cert_corner (n : Nat) {b : Int → Bool} {L : List Int}
    (hc : Cert (fun x => evol x n 0) b L) :
    -(n : Int) ∈ L → L.erase (-(n : Int)) ≠ [] → ∀ a : Bool,
      Cert (fun x => evol x n 0) (setCell b (-(n : Int)) a) (L.erase (-(n : Int))) := by
  induction hc with
  | @sum base vars hd hs =>
    intro hm hne a
    have hdE := distinct_erase hd (-(n : Int))
    have hnE := not_mem_erase_self hd (-(n : Int))
    rw [signedSubcubeSum_perm _ (List.perm_cons_erase hm), corner_halving n base _ hnE hne] at hs
    refine .sum hdE (xor_ne n base _ hnE hne (c := false) ?_ a)
    intro h; apply hs; rw [h]; rfl
  | @split base vars choose hd hlen ch ih =>
    intro hm hne a
    have hdE := distinct_erase hd (-(n : Int))
    have hnE := not_mem_erase_self hd (-(n : Int))
    have l0 := List.length_erase_of_mem hm
    by_cases h2 : 2 ≤ (vars.erase (-(n : Int))).length
    · refine .split choose hdE h2 (fun v hv => ?_)
      have hv' := (List.Nodup.mem_erase_iff (distinct_nodup hd)).mp hv
      have hmv : -(n : Int) ∈ vars.erase v :=
        (List.Nodup.mem_erase_iff (distinct_nodup hd)).mpr ⟨Ne.symm hv'.1, hm⟩
      have hne' : (vars.erase v).erase (-(n : Int)) ≠ [] := by
        intro he
        have l1 := List.length_erase_of_mem hv'.2
        have l2 := List.length_erase_of_mem hmv
        rw [he] at l2; simp at l2; omega
      have := ih v hv'.2 hmv hne' a
      rw [setCell_comm' base _ _ hv'.1, List.erase_comm] at this
      exact this
    · have hs := cert_short _ (ch (-(n : Int)) hm) (by omega)
      exact .sum hdE (xor_ne n base _ hnE hne hs a)

/-! ### 3. The positions of the adversary -/

/-- `B` with every cell of `V` set white. Every position of the adversary has this base, off its
unread cells. -/
private def whiten (B : Int → Bool) (V : List Int) : Int → Bool :=
  fun q => if q ∈ V then false else B q

private theorem whiten_mem {B : Int → Bool} {V : List Int} {q : Int} (h : q ∈ V) :
    whiten B V q = false := by
  simp [whiten, h]

/-- The hypothesis on an interior cell `k` of `V`: some color of `x k` gives a certificate on the
rest, (1) with nothing else read, (2) with `x (n - 1)` read white, (3) with `x n` read white. The
color may differ between the three. -/
def Faces (n : Nat) (B : Int → Bool) (V : List Int) (k : Int) : Prop :=
  (∃ a : Bool, Cert (fun x => evol x n 0) (setCell B k a) (V.erase k)) ∧
  (∃ a : Bool, Cert (fun x => evol x n 0) (setCell (setCell B ((n : Int) - 1) false) k a)
      ((V.erase ((n : Int) - 1)).erase k)) ∧
  (∃ a : Bool, Cert (fun x => evol x n 0) (setCell (setCell B (n : Int) false) k a)
      ((V.erase (n : Int)).erase k))

/-- A position: unread cells `vs`, a sublist of `V` that holds every interior cell of `V`. -/
private structure Pos (n : Nat) (V vs : List Int) : Prop where
  dist : DistinctList vs
  sub : ∀ q, q ∈ vs → q ∈ V
  inter : ∀ q, q ∈ V → q ≠ -(n : Int) → q ≠ (n : Int) - 1 → q ≠ (n : Int) → q ∈ vs

private theorem Pos.memchar {n : Nat} {V vs : List Int} (hP : Pos n V vs) (q : Int) :
    q ∈ vs ↔ q ∈ V ∧ (q = -(n : Int) → -(n : Int) ∈ vs) ∧
      (q = (n : Int) - 1 → (n : Int) - 1 ∈ vs) ∧ (q = (n : Int) → (n : Int) ∈ vs) := by
  constructor
  · intro h
    exact ⟨hP.sub q h, fun e => e ▸ h, fun e => e ▸ h, fun e => e ▸ h⟩
  · rintro ⟨hV, h0, h1, h2⟩
    by_cases e0 : q = -(n : Int)
    · exact e0 ▸ h0 e0
    by_cases e1 : q = (n : Int) - 1
    · exact e1 ▸ h1 e1
    by_cases e2 : q = (n : Int)
    · exact e2 ▸ h2 e2
    exact hP.inter q hV e0 e1 e2

private theorem Pos.erase {n : Nat} {V vs : List Int} (hP : Pos n V vs) (v : Int)
    (hv : v = -(n : Int) ∨ v = (n : Int) - 1 ∨ v = (n : Int)) : Pos n V (vs.erase v) where
  dist := distinct_erase hP.dist v
  sub := fun q hq => hP.sub q (List.mem_of_mem_erase hq)
  inter := fun q hq e0 e1 e2 => (List.mem_erase_of_ne (by intro e; subst e; omega)).mpr
    (hP.inter q hq e0 e1 e2)

/-- Move a certificate to a position that has also read `x (-n)` white. -/
private theorem cert_corner_white (n : Nat) {b : Int → Bool} {L M : List Int}
    (hc : Cert (fun x => evol x n 0) b L) (hb : b (-(n : Int)) = false) (hM : DistinctList M)
    (hnM : -(n : Int) ∉ M) {e : Int} (he : e ∈ M) (h : ∀ q, q ∈ L ↔ q ∈ M ∨ q = -(n : Int)) :
    Cert (fun x => evol x n 0) b M := by
  have hdL := cert_distinct _ hc
  have hm : -(n : Int) ∈ L := (h _).mpr (Or.inr rfl)
  have heL : e ∈ L.erase (-(n : Int)) :=
    (List.Nodup.mem_erase_iff (distinct_nodup hdL)).mpr
      ⟨fun x => hnM (x ▸ he), (h e).mpr (Or.inl he)⟩
  have hne : L.erase (-(n : Int)) ≠ [] := by intro hz; rw [hz] at heL; simp at heL
  have c := cert_corner n hc hm hne false
  rw [setCell_eq_self b _ false hb] at c
  refine cert_mem _ c hM (fun q => ?_)
  rw [List.Nodup.mem_erase_iff (distinct_nodup hdL), h]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact h2
    · exact absurd h2 h1
  · intro hq; exact ⟨fun x => hnM (x ▸ hq), Or.inl hq⟩

/-! ### 4. Interior faces at every position with a right edge cell unread -/

set_option hygiene false in
/-- Membership arithmetic for the positions. -/
local macro "memt" : tactic =>
  `(tactic| (
    intro q
    simp only [List.Nodup.mem_erase_iff, List.Nodup.erase, hVn, hvsn, List.mem_cons]
    rw [hP.memchar q]
    by_cases hq : q ∈ V
    · simp [hq, ha, e1, e2] <;> omega
    · have x0 : q ≠ -(n : Int) := fun e => hq (e ▸ h0)
      have x1 : q ≠ (n : Int) - 1 := fun e => hq (e ▸ h1)
      have x2 : q ≠ (n : Int) := fun e => hq (e ▸ h2)
      simp [hq, x0, x1, x2]))

private theorem face (n : Nat) (hn : 1 ≤ n) (Bw : Int → Bool) {V : List Int} (hV : DistinctList V)
    (h0 : -(n : Int) ∈ V) (h1 : (n : Int) - 1 ∈ V) (h2 : (n : Int) ∈ V)
    (hw0 : Bw (-(n : Int)) = false) (hw1 : Bw ((n : Int) - 1) = false)
    (hw2 : Bw (n : Int) = false)
    {vs : List Int} (hP : Pos n V vs) (k : Int) (hk0 : k ≠ -(n : Int))
    (hk1 : k ≠ (n : Int) - 1) (hk2 : k ≠ (n : Int))
    (hF : Faces n Bw V k) (hr : (n : Int) - 1 ∈ vs ∨ (n : Int) ∈ vs) :
    ∃ a : Bool, Cert (fun x => evol x n 0) (setCell Bw k a) (vs.erase k) := by
  obtain ⟨⟨a0, c0⟩, ⟨a1, c1⟩, ⟨a2, c2⟩⟩ := hF
  have hVn := distinct_nodup hV
  have hvsn := distinct_nodup hP.dist
  have hM := distinct_erase hP.dist k
  have hnM : ∀ a : Bool, setCell Bw k a (-(n : Int)) = false := by
    intro a; simp [setCell, Ne.symm hk0, hw0]
  rw [setCell_eq_self Bw _ false hw1] at c1
  rw [setCell_eq_self Bw _ false hw2] at c2
  have hmem : ∀ e, e ∈ vs → e ≠ k → e ∈ vs.erase k := fun e he hek =>
    (List.mem_erase_of_ne hek).mpr he
  by_cases ha : -(n : Int) ∈ vs <;> by_cases e1 : (n : Int) - 1 ∈ vs <;>
    by_cases e2 : (n : Int) ∈ vs
  · exact ⟨a0, cert_mem _ c0 hM (by memt)⟩
  · exact ⟨a2, cert_mem _ c2 hM (by memt)⟩
  · exact ⟨a1, cert_mem _ c1 hM (by memt)⟩
  · exact absurd hr (by simp [e1, e2])
  · exact ⟨a0, cert_corner_white n c0 (hnM a0) hM (fun x => ha (List.mem_of_mem_erase x))
      (hmem _ e2 (Ne.symm hk2)) (by memt)⟩
  · exact ⟨a2, cert_corner_white n c2 (hnM a2) hM (fun x => ha (List.mem_of_mem_erase x))
      (hmem _ e1 (Ne.symm hk1)) (by memt)⟩
  · exact ⟨a1, cert_corner_white n c1 (hnM a1) hM (fun x => ha (List.mem_of_mem_erase x))
      (hmem _ e2 (Ne.symm hk2)) (by memt)⟩
  · exact absurd hr (by simp [e1, e2])

/-! ### 5. The adversary -/

open Classical in
/-- The adversary's answer at the position `vs`: an interior cell gets black if black has a
certificate there, else white; the corner and the right edge cells get white. -/
private noncomputable def pick (n : Nat) (Bw : Int → Bool) (vs : List Int) (v : Int) : Bool :=
  decide (v ≠ -(n : Int) ∧ v ≠ (n : Int) - 1 ∧ v ≠ (n : Int)) &&
    decide (Cert (fun x => evol x n 0) (setCell Bw v true) (vs.erase v))

open Classical in
private theorem pick_true {n : Nat} {Bw : Int → Bool} {vs : List Int} {v : Int}
    (h : v ≠ -(n : Int) ∧ v ≠ (n : Int) - 1 ∧ v ≠ (n : Int))
    (hT : Cert (fun x => evol x n 0) (setCell Bw v true) (vs.erase v)) :
    pick n Bw vs v = true := by
  unfold pick; rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact ⟨h, hT⟩

open Classical in
private theorem pick_false {n : Nat} {Bw : Int → Bool} {vs : List Int} {v : Int}
    (h : ¬ ((v ≠ -(n : Int) ∧ v ≠ (n : Int) - 1 ∧ v ≠ (n : Int)) ∧
      Cert (fun x => evol x n 0) (setCell Bw v true) (vs.erase v))) :
    pick n Bw vs v = false := by
  unfold pick
  rw [← Bool.not_eq_true]
  intro hb
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hb
  exact h hb

private theorem cert_pos (n : Nat) (hn : 1 ≤ n) (Bw : Int → Bool) {V : List Int} (hV : DistinctList V)
    (h0 : -(n : Int) ∈ V) (h1 : (n : Int) - 1 ∈ V) (h2 : (n : Int) ∈ V)
    (hw : ∀ q, q ∈ V → Bw q = false)
    (hin : ∃ k, k ∈ V ∧ k ≠ -(n : Int) ∧ k ≠ (n : Int) - 1 ∧ k ≠ (n : Int))
    (hg : Cert (fun x => evol x n 0) Bw ((V.erase ((n : Int) - 1)).erase (n : Int)))
    (hF : ∀ k, k ∈ V → k ≠ -(n : Int) → k ≠ (n : Int) - 1 → k ≠ (n : Int) → Faces n Bw V k) :
    ∀ (m : Nat) (vs : List Int), vs.length = m → Pos n V vs →
      Cert (fun x => evol x n 0) Bw vs := by
  obtain ⟨k0, hk0V, hk00, hk01, hk02⟩ := hin
  have hVn := distinct_nodup hV
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro vs hlen hP
  have hvsn := distinct_nodup hP.dist
  have hk0 : k0 ∈ vs := hP.inter k0 hk0V hk00 hk01 hk02
  by_cases hr : (n : Int) - 1 ∈ vs ∨ (n : Int) ∈ vs
  · refine Cert.split (pick n Bw vs) hP.dist ?_ ?_
    · obtain ⟨e, he, hek⟩ : ∃ e, e ∈ vs ∧ e ≠ k0 := by
        rcases hr with h | h
        · exact ⟨_, h, Ne.symm hk01⟩
        · exact ⟨_, h, Ne.symm hk02⟩
      have := List.length_erase_of_mem he
      have := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm hek)).mpr hk0)
      omega
    · intro v hv
      by_cases hint : v ≠ -(n : Int) ∧ v ≠ (n : Int) - 1 ∧ v ≠ (n : Int)
      · obtain ⟨a, ha⟩ := face n hn Bw hV h0 h1 h2 (hw _ h0) (hw _ h1) (hw _ h2) hP v
          hint.1 hint.2.1 hint.2.2 (hF v (hP.sub v hv) hint.1 hint.2.1 hint.2.2) hr
        by_cases hT : Cert (fun x => evol x n 0) (setCell Bw v true) (vs.erase v)
        · rw [pick_true hint hT]; exact hT
        · rw [pick_false (fun h => hT h.2)]
          cases a
          · exact ha
          · exact absurd ha hT
      · have hv' : v = -(n : Int) ∨ v = (n : Int) - 1 ∨ v = (n : Int) := by omega
        rw [pick_false (fun h => hint h.1), setCell_eq_self Bw v false (hw v (hP.sub v hv))]
        have := List.length_erase_of_mem hv
        have := List.length_pos_of_mem hv
        exact ih _ (by omega) _ rfl (hP.erase v hv')
  · rw [not_or] at hr
    obtain ⟨e1, e2⟩ := hr
    have hM := hP.dist
    by_cases ha : -(n : Int) ∈ vs
    · exact cert_mem _ hg hM (by memt)
    · exact cert_corner_white n hg (hw _ h0) hM ha hk0 (by memt)

/-! ### 6. The repeatable rescue -/

set_option hygiene false in
/-- Agreement of two bases off the summed cells. -/
local macro "agr" : tactic =>
  `(tactic| (
    intro q hq
    simp only [List.Nodup.mem_erase_iff, List.Nodup.erase, hVn] at hq
    unfold whiten setCell
    by_cases hqV : q ∈ V
    · simp only [hqV, and_true, ↓reduceIte] at hq ⊢
      repeat' split
      all_goals first | rfl | omega
    · have x0 : q ≠ (n : Int) - 1 := fun e => hqV (e ▸ h1)
      have x1 : q ≠ (n : Int) := fun e => hqV (e ▸ h2)
      have xk : q ≠ k := fun e => hqV (e ▸ hkV)
      simp only [hqV, ↓reduceIte]
      repeat' split
      all_goals first | rfl | omega))

/-- **Repeatable rescue.** Let `1 ≤ n`. Any base `B` and any duplicate-free list `V` of summed cells
that holds the left corner `-n`, both right edge cells `n - 1` and `n`, and some other cell. If the
subcube with both right edge cells white has a certificate (`hg`), and every other cell `k` of `V`
satisfies `Faces`, then the whole subcube has a certificate. -/
theorem repeat_rescue (n : Nat) (hn : 1 ≤ n) (B : Int → Bool) (V : List Int) (hV : DistinctList V)
    (h0 : -(n : Int) ∈ V) (h1 : (n : Int) - 1 ∈ V) (h2 : (n : Int) ∈ V)
    (hin : ∃ k, k ∈ V ∧ k ≠ -(n : Int) ∧ k ≠ (n : Int) - 1 ∧ k ≠ (n : Int))
    (hg : Cert (fun x => evol x n 0) (setCell (setCell B ((n : Int) - 1) false) (n : Int) false)
      ((V.erase ((n : Int) - 1)).erase (n : Int)))
    (hk : ∀ k, k ∈ V → k ≠ -(n : Int) → k ≠ (n : Int) - 1 → k ≠ (n : Int) → Faces n B V k) :
    Cert (fun x => evol x n 0) B V := by
  have hVn := distinct_nodup hV
  have hw : ∀ q, q ∈ V → whiten B V q = false := fun q h => whiten_mem h
  have hg' : Cert (fun x => evol x n 0) (whiten B V)
      ((V.erase ((n : Int) - 1)).erase (n : Int)) := by
    refine cert_base _ hg _ ?_
    obtain ⟨k, hkV, -⟩ : ∃ k, k ∈ V ∧ True := ⟨_, h2, trivial⟩
    agr
  have hF : ∀ k, k ∈ V → k ≠ -(n : Int) → k ≠ (n : Int) - 1 → k ≠ (n : Int) →
      Faces n (whiten B V) V k := by
    intro k hkV hk0 hk1 hk2
    obtain ⟨⟨a0, c0⟩, ⟨a1, c1⟩, ⟨a2, c2⟩⟩ := hk k hkV hk0 hk1 hk2
    refine ⟨⟨a0, cert_base _ c0 _ ?_⟩, ⟨a1, cert_base _ c1 _ ?_⟩, ⟨a2, cert_base _ c2 _ ?_⟩⟩
    · agr
    · agr
    · agr
  have c := cert_pos n hn (whiten B V) hV h0 h1 h2 hw hin hg' hF _ V rfl
    { dist := hV, sub := fun _ h => h, inter := fun q h _ _ _ => h }
  refine cert_base _ c _ (fun q hq => ?_)
  simp [whiten, hq]

/-- A nonzero signed sum on a face of `x k` gives all three parts of `Faces`, by the right-corner
drops. -/
theorem faces_of_sum (n : Nat) (hn : 1 ≤ n) (B : Int → Bool) {V : List Int} (hV : DistinctList V)
    (h1 : (n : Int) - 1 ∈ V) (h2 : (n : Int) ∈ V) (k : Int) (hk1 : k ≠ (n : Int) - 1)
    (hk2 : k ≠ (n : Int)) (a : Bool)
    (h : signedSubcubeSum (setCell B k a) (V.erase k) (fun x => evol x n 0) ≠ 0) :
    Faces n B V k := by
  have hdk := distinct_erase hV k
  have m1 : (n : Int) - 1 ∈ V.erase k := (List.mem_erase_of_ne (Ne.symm hk1)).mpr h1
  have m2 : (n : Int) ∈ V.erase k := (List.mem_erase_of_ne (Ne.symm hk2)).mpr h2
  refine ⟨⟨a, .sum hdk h⟩, ⟨a, .sum ?_ ?_⟩, ⟨a, .sum ?_ ?_⟩⟩
  · exact distinct_erase (distinct_erase hV _) k
  · rw [signedSubcubeSum_perm _ (List.perm_cons_erase m1)] at h
    have e := drop_second_right n hn ((n : Int) - 1) rfl (setCell B k a) []
      ((V.erase k).erase ((n : Int) - 1)) (distinct_erase hdk _) (not_mem_erase_self hdk _)
      (by rw [show (n : Int) - 1 + 1 = n by omega]
          exact (List.mem_erase_of_ne (by omega)).mpr m2)
    simp only [List.nil_append] at e
    rw [e, setCell_comm' B _ _ hk1, List.erase_comm] at h
    exact h
  · exact distinct_erase (distinct_erase hV _) k
  · rw [signedSubcubeSum_perm _ (List.perm_cons_erase m2)] at h
    have e := drop_right_corner n (n : Int) rfl (setCell B k a) []
      ((V.erase k).erase (n : Int)) (distinct_erase hdk _) (not_mem_erase_self hdk _)
      ((List.mem_erase_of_ne (by omega)).mpr m1)
    simp only [List.nil_append] at e
    rw [e, setCell_comm' B _ _ hk2, List.erase_comm] at h
    exact h

/-- **Repeatable rescue, signed-sum form.** Any base and subcube as in `repeat_rescue`; the
hypotheses are nonzero signed sums, and each interior cell may take either color. -/
theorem repeat_rescue_sum (n : Nat) (hn : 1 ≤ n) (B : Int → Bool) (V : List Int)
    (hV : DistinctList V)
    (h0 : -(n : Int) ∈ V) (h1 : (n : Int) - 1 ∈ V) (h2 : (n : Int) ∈ V)
    (hin : ∃ k, k ∈ V ∧ k ≠ -(n : Int) ∧ k ≠ (n : Int) - 1 ∧ k ≠ (n : Int))
    (hg : signedSubcubeSum (setCell (setCell B ((n : Int) - 1) false) (n : Int) false)
      ((V.erase ((n : Int) - 1)).erase (n : Int)) (fun x => evol x n 0) ≠ 0)
    (hk : ∀ k, k ∈ V → k ≠ -(n : Int) → k ≠ (n : Int) - 1 → k ≠ (n : Int) →
      ∃ a : Bool, signedSubcubeSum (setCell B k a) (V.erase k) (fun x => evol x n 0) ≠ 0) :
    Cert (fun x => evol x n 0) B V :=
  repeat_rescue n hn B V hV h0 h1 h2 hin
    (.sum (distinct_erase (distinct_erase hV _) _) hg)
    (fun k hkV hk0 hk1 hk2 => by
      obtain ⟨a, ha⟩ := hk k hkV hk0 hk1 hk2
      exact faces_of_sum n hn B hV h1 h2 k hk1 hk2 a ha)

/-! ### 7. The full cone -/

private theorem mem_cone (n : Nat) (q : Int) :
    q ∈ coneVarsDesc (n : Int) (2 * n + 1) ↔ -(n : Int) ≤ q ∧ q ≤ n := by
  rw [mem_coneVarsDesc']; omega

/-- **Repeatable rescue on the full cone, certificate form.** -/
theorem repeat_rescue_cone (n : Nat) (hn : 2 ≤ n)
    (hg : Cert (fun x => evol x n 0) (fun _ => false)
      (((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (n : Int)))
    (hk : ∀ k : Int, -(n : Int) < k → k < (n : Int) - 1 →
      Faces n (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1)) k) :
    Cert (fun x => evol x n 0) (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1)) := by
  refine repeat_rescue n (by omega) _ _ (distinct_coneVarsDesc _ _) ((mem_cone n _).mpr (by omega))
    ((mem_cone n _).mpr (by omega)) ((mem_cone n _).mpr (by omega))
    ⟨0, (mem_cone n _).mpr (by omega), by omega, by omega, by omega⟩ ?_
    (fun k hkV hk0 hk1 hk2 => hk k (by have := (mem_cone n k).mp hkV; omega)
      (by have := (mem_cone n k).mp hkV; omega))
  refine cert_base _ hg _ (fun q _ => ?_)
  simp [setCell]

/-- **Evasiveness from the repeatable rescue.** Under the hypotheses of `repeat_rescue_cone`, every
decision tree computing `evol · n 0` has depth at least `2 n + 1`. -/
theorem repeat_rescue_evasive (n : Nat) (hn : 2 ≤ n)
    (hg : Cert (fun x => evol x n 0) (fun _ => false)
      (((coneVarsDesc (n : Int) (2 * n + 1)).erase ((n : Int) - 1)).erase (n : Int)))
    (hk : ∀ k : Int, -(n : Int) < k → k < (n : Int) - 1 →
      Faces n (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1)) k) :
    ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth :=
  evasive_of_cert n (repeat_rescue_cone n hn hg hk)

/-- **The rescue.** If the signed sum over `x (-n), …, x (n - 2)`, with `x (n - 1)` and `x n`
white, is not zero (`hg`), and for every interior cell `-n < k < n - 1` the signed sum over the
rest of the cone with `x k` black is not zero (`hk`), then the full cone has a certificate. -/
theorem rescue (n : Nat) (hn : 2 ≤ n)
    (hg : signedSubcubeSum (fun _ => false) (coneVarsDesc ((n : Int) - 2) (2 * n - 1))
      (fun x => evol x n 0) ≠ 0)
    (hk : ∀ k : Int, -(n : Int) < k → k < (n : Int) - 1 →
      signedSubcubeSum (setCell (fun _ => false) k true)
        ((coneVarsDesc (n : Int) (2 * n + 1)).erase k) (fun x => evol x n 0) ≠ 0) :
    Cert (fun x => evol x n 0) (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1)) := by
  have hV := distinct_coneVarsDesc (n : Int) (2 * n + 1)
  have hVn := distinct_nodup hV
  refine repeat_rescue_sum n (by omega) _ _ hV ((mem_cone n _).mpr (by omega))
    ((mem_cone n _).mpr (by omega)) ((mem_cone n _).mpr (by omega))
    ⟨0, (mem_cone n _).mpr (by omega), by omega, by omega, by omega⟩ ?_
    (fun k hkV hk0 hk1 hk2 => ⟨true, hk k (by have := (mem_cone n k).mp hkV; omega)
      (by have := (mem_cone n k).mp hkV; omega)⟩)
  have e : setCell (setCell (fun _ => false) ((n : Int) - 1) false) (n : Int) false =
      (fun _ => false) := by funext q; simp [setCell]
  rw [e, ← signedSubcubeSum_perm _ (perm_of_mem (distinct_coneVarsDesc ((n : Int) - 2) (2 * n - 1))
    (distinct_erase (distinct_erase hV _) _) (fun q => by
      simp only [List.Nodup.mem_erase_iff, List.Nodup.erase, hVn, mem_coneVarsDesc']
      omega))]
  exact hg

/-- **Evasiveness from the rescue.** Under the hypotheses of `rescue`, every decision tree
computing `evol · n 0` has depth at least `2 n + 1`. -/
theorem rescue_evasive (n : Nat) (hn : 2 ≤ n)
    (hg : signedSubcubeSum (fun _ => false) (coneVarsDesc ((n : Int) - 2) (2 * n - 1))
      (fun x => evol x n 0) ≠ 0)
    (hk : ∀ k : Int, -(n : Int) < k → k < (n : Int) - 1 →
      signedSubcubeSum (setCell (fun _ => false) k true)
        ((coneVarsDesc (n : Int) (2 * n + 1)).erase k) (fun x => evol x n 0) ≠ 0) :
    ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth :=
  evasive_of_cert n (rescue n hn hg hk)

/-- The index convention of `rescue`: for `n = 4`, `hg` sums over the cells `-4, …, 2`. -/
example : coneVarsDesc (((4 : Nat) : Int) - 2) (2 * 4 - 1) = [-4, -3, -2, -1, 0, 1, 2] := by decide

/-! ### 8. Evasiveness at every `t`, from the `n` with a zero top term -/

/-- **Reduction.** If every `n ≥ 2` has `rule30Delta n ≠ 0`, or the two signed-sum conditions of
`rescue`, then for every `t` every decision tree computing `evol · t 0` has depth at least
`2 t + 1`. -/
theorem evasive_of_delta_or_rescue
    (h : ∀ n : Nat, 2 ≤ n → rule30Delta n ≠ 0 ∨
      (signedSubcubeSum (fun _ => false) (coneVarsDesc ((n : Int) - 2) (2 * n - 1))
          (fun x => evol x n 0) ≠ 0 ∧
        ∀ k : Int, -(n : Int) < k → k < (n : Int) - 1 →
          signedSubcubeSum (setCell (fun _ => false) k true)
            ((coneVarsDesc (n : Int) (2 * n + 1)).erase k) (fun x => evol x n 0) ≠ 0)) :
    ∀ (t : Nat) (T : DTree), (∀ x, T.eval x = evol x t 0) → 2 * t + 1 ≤ T.depth := by
  intro t T hT
  have hΔ : ∀ n : Nat, rule30Delta n ≠ 0 →
      ∀ T : DTree, (∀ x, T.eval x = evol x n 0) → 2 * n + 1 ≤ T.depth :=
    fun n hn => evasive_of_cert n (Cert.sum (distinct_coneVarsDesc _ _) hn)
  match t, hT with
  | 0, hT => exact hΔ 0 (by decide) T hT
  | 1, hT => exact hΔ 1 (by decide) T hT
  | n + 2, hT =>
    rcases h (n + 2) (by omega) with h1 | ⟨hg, hk⟩
    · exact hΔ (n + 2) h1 T hT
    · exact rescue_evasive (n + 2) (by omega) hg hk T hT

end Ruliology.CellularAutomata.Rule30EvasivenessRescue
