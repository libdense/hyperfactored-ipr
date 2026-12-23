/-
  IprProofSpliceRepair.lean
  Pure-kernel Lean 4.37.1 meta-theory for ipr-proof (Pillar p1, Part 3: 4 Theorems).
  Certifies I3 surgical proof-DAG causal-cone refactoring, O(1) nested Prefix-XOR
  library digest updates, sparse N5 rollback, and exact work conservation.
  Zero Mathlib, zero sorryAx, zero native_decide, zero custom axioms.
-/

namespace IprProofSpliceRepair

/- ============================================================================
   Theorem 9: O(1) Nested Prefix-XOR Proof-Library Integrity Digest Update
   ============================================================================ -/

def xorFold : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | x :: xs => x ^^^ xorFold xs

def listGet64 : List (BitVec 64) → Nat → BitVec 64
  | [], _ => 0#64
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGet64 xs k

def listSet : List (BitVec 64) → Nat → BitVec 64 → List (BitVec 64)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: listSet xs k v

theorem xorFold_set_exact :
    ∀ (xs : List (BitVec 64)) (k : Nat) (v' : BitVec 64),
      k < xs.length →
      xorFold (listSet xs k v') = xorFold xs ^^^ listGet64 xs k ^^^ v'
  | [], _, _, hk => by contradiction
  | x :: xs, 0, v', _ => by
    simp only [listSet, xorFold, listGet64]
    rw [BitVec.xor_comm x (xorFold xs)]
    rw [BitVec.xor_assoc (xorFold xs) x x, BitVec.xor_self]
    simp only [BitVec.xor_zero]
    rw [BitVec.xor_comm]
  | x :: xs, k + 1, v', hk => by
    simp only [listSet, xorFold, listGet64]
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    rw [xorFold_set_exact xs k v' hk']
    rw [BitVec.xor_assoc x (xorFold xs) (listGet64 xs k)]
    rw [BitVec.xor_assoc x (xorFold xs ^^^ listGet64 xs k) v']

/-- THEOREM 9 (O(1) Prefix-XOR Proof-Library Digest Splice):
    Editing one proof step inside section j of a proof library updates the section digest
    and global library digest in O(1) via S_global ^^^ old_val ^^^ new_val. -/
theorem ipr_proof_prefix_xor_digest_splice
    (sections : List (BitVec 64)) (sec_j : List (BitVec 64))
    (j m : Nat) (new_val : BitVec 64)
    (hj : j < sections.length) (hm : m < sec_j.length)
    (hsummary : listGet64 sections j = xorFold sec_j) :
    xorFold (listSet sections j (xorFold (listSet sec_j m new_val))) =
      xorFold sections ^^^ listGet64 sec_j m ^^^ new_val := by
  rw [xorFold_set_exact sections j _ hj]
  rw [xorFold_set_exact sec_j m new_val hm]
  rw [hsummary]
  rw [BitVec.xor_assoc (xorFold sec_j) (listGet64 sec_j m) new_val]
  rw [← BitVec.xor_assoc (xorFold sections ^^^ xorFold sec_j) (xorFold sec_j) (listGet64 sec_j m ^^^ new_val)]
  rw [BitVec.xor_assoc (xorFold sections) (xorFold sec_j) (xorFold sec_j)]
  simp only [BitVec.xor_self, BitVec.xor_zero]
  rw [← BitVec.xor_assoc]

/- ============================================================================
   Theorem 10: Surgical Proof-DAG Causal-Cone Soundness (N3a Vacuum Skip)
   ============================================================================ -/

abbrev LibState (M : Nat) := Fin M → BitVec 64

structure ProofDagNode (M : Nat) where
  reads : Fin M → Bool
  wslot : Fin M
  check : LibState M → BitVec 64
  local_dep : ∀ s1 s2 : LibState M,
    (∀ m : Fin M, reads m = true → s1 m = s2 m) → check s1 = check s2

def applyDagNode {M : Nat} (nd : ProofDagNode M) (s : LibState M) : LibState M :=
  fun m => if m = nd.wslot then nd.check s else s m

def replayDagFull {M : Nat} : List (ProofDagNode M) → LibState M → LibState M
  | [], s => s
  | nd :: rest, s => replayDagFull rest (applyDagNode nd s)

def replayDagSplice {M : Nat} :
    List (ProofDagNode M) → LibState M → LibState M → (Fin M → Bool) → LibState M
  | [], _, s_cur, _ => s_cur
  | nd :: rest, s_base, s_cur, dirty =>
    let s_base' := applyDagNode nd s_base
    let touches := decide (∃ m : Fin M, nd.reads m = true ∧ dirty m = true)
    if touches then
      let s_cur' := applyDagNode nd s_cur
      let dirty' : Fin M → Bool := fun m => if m = nd.wslot then true else dirty m
      replayDagSplice rest s_base' s_cur' dirty'
    else
      -- N3a = VACUUM: skip unaffected proof node in O(1), reuse baseline proof slot!
      let s_cur' : LibState M := fun m => if m = nd.wslot then s_base' nd.wslot else s_cur m
      let dirty' : Fin M → Bool := fun m => if m = nd.wslot then false else dirty m
      replayDagSplice rest s_base' s_cur' dirty'

theorem dag_splice_eq_full_inv {M : Nat} :
    ∀ (nodes : List (ProofDagNode M)) (s_base s_cur : LibState M) (dirty : Fin M → Bool),
      (∀ m : Fin M, dirty m = false → s_cur m = s_base m) →
      replayDagSplice nodes s_base s_cur dirty = replayDagFull nodes s_cur
  | [], _, _, _, _ => rfl
  | nd :: rest, s_base, s_cur, dirty, hinv => by
    simp only [replayDagSplice, replayDagFull]
    by_cases ht : decide (∃ m : Fin M, nd.reads m = true ∧ dirty m = true) = true
    · simp only [ht, ite_true]
      apply dag_splice_eq_full_inv
      intro m hm
      by_cases hw : m = nd.wslot
      · subst hw; simp only [ite_true] at hm; contradiction
      · simp only [hw, ite_false] at hm
        simp only [applyDagNode, hw, ite_false]
        exact hinv m hm
    · simp only [ht]
      have hno : ¬ ∃ m : Fin M, nd.reads m = true ∧ dirty m = true := by
        intro hex
        exact ht (decide_eq_true hex)
      have hagree : ∀ m : Fin M, nd.reads m = true → s_cur m = s_base m := by
        intro m hrm
        cases hdm : dirty m with
        | false => exact hinv m hdm
        | true => exact False.elim (hno ⟨m, hrm, hdm⟩)
      have heval : nd.check s_cur = nd.check s_base := nd.local_dep s_cur s_base hagree
      have hstate_eq :
          (fun m => if m = nd.wslot then applyDagNode nd s_base nd.wslot else s_cur m) =
          applyDagNode nd s_cur := by
        funext m
        by_cases hw : m = nd.wslot
        · subst hw
          simp only [applyDagNode, ite_true, heval]
        · simp only [applyDagNode, hw, ite_false]
      rw [hstate_eq]
      apply dag_splice_eq_full_inv
      intro m hm
      by_cases hw : m = nd.wslot
      · subst hw
        simp only [applyDagNode, ite_true, heval]
      · simp only [hw, ite_false] at hm
        simp only [applyDagNode, hw, ite_false]
        exact hinv m hm

/-- THEOREM 10 (Surgical Proof-DAG Causal-Cone Soundness):
    After editing an early lemma so that `s_edit` differs from `s_base` only on `dirty`,
    re-checking strictly the forward causal dependency cone (skipping all clean nodes via
    N3a = VACUUM) yields a final proof-library state bit-identical to full sequential replay. -/
theorem ipr_proof_dag_cone_sound {M : Nat}
    (nodes : List (ProofDagNode M))
    (s_base s_edit : LibState M)
    (dirty : Fin M → Bool)
    (hinit : ∀ m : Fin M, dirty m = false → s_edit m = s_base m) :
    replayDagSplice nodes s_base s_edit dirty = replayDagFull nodes s_edit :=
  dag_splice_eq_full_inv nodes s_base s_edit dirty hinit

/- ============================================================================
   Theorem 11: Sparse N5 Involutory XOR Proof-Refactor Rollback Exactness
   ============================================================================ -/

def sparseXorUndo {M : Nat} (s_cur delta : LibState M) (touched : Fin M → Bool) : LibState M :=
  fun m => if touched m = true then s_cur m ^^^ delta m else s_cur m

/-- THEOREM 11 (Sparse N5 Rollback Involution):
    If a speculative proof-library refactor modifies only slots where `touched m = true`,
    applying sparse XOR delta `s_orig m ^^^ s_new m` restores `s_orig` bit-identically with
    zero writes to untouched proof slots. -/
theorem ipr_proof_splice_n5_rollback_exact {M : Nat}
    (s_orig s_new : LibState M) (touched : Fin M → Bool)
    (hclean : ∀ m : Fin M, touched m = false → s_new m = s_orig m) :
    ∀ m : Fin M,
      sparseXorUndo s_new (fun i => s_orig i ^^^ s_new i) touched m = s_orig m := by
  intro m
  simp only [sparseXorUndo]
  cases htm : touched m with
  | true =>
    simp only [ite_true]
    rw [BitVec.xor_comm (s_orig m) (s_new m)]
    rw [← BitVec.xor_assoc (s_new m) (s_new m) (s_orig m), BitVec.xor_self, BitVec.zero_xor]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact hclean m htm

/- ============================================================================
   Theorem 12: Proof-Refactoring Work Conservation & Dense 1.00x Boundary
   ============================================================================ -/

def countRechecked {M : Nat} : List (ProofDagNode M) → (Fin M → Bool) → Nat
  | [], _ => 0
  | nd :: rest, dirty =>
    let touches := decide (∃ m : Fin M, nd.reads m = true ∧ dirty m = true)
    if touches then
      1 + countRechecked rest (fun m => if m = nd.wslot then true else dirty m)
    else
      countRechecked rest (fun m => if m = nd.wslot then false else dirty m)

def countSkipped {M : Nat} : List (ProofDagNode M) → (Fin M → Bool) → Nat
  | [], _ => 0
  | nd :: rest, dirty =>
    let touches := decide (∃ m : Fin M, nd.reads m = true ∧ dirty m = true)
    if touches then
      countSkipped rest (fun m => if m = nd.wslot then true else dirty m)
    else
      1 + countSkipped rest (fun m => if m = nd.wslot then false else dirty m)

/-- THEOREM 12 (Proof-Refactoring Work Conservation):
    Every proof-DAG node is either re-checked or cleanly N3a-vacuum-skipped:
    `countRechecked + countSkipped = nodes.length`. -/
theorem ipr_proof_refactor_work_conservation {M : Nat} :
    ∀ (nodes : List (ProofDagNode M)) (dirty : Fin M → Bool),
      countRechecked nodes dirty + countSkipped nodes dirty = nodes.length
  | [], _ => rfl
  | nd :: rest, dirty => by
    simp only [countRechecked, countSkipped, List.length]
    cases decide (∃ m : Fin M, nd.reads m = true ∧ dirty m = true) with
    | true =>
      simp only [ite_true]
      have ih := ipr_proof_refactor_work_conservation rest
        (fun m => if m = nd.wslot then true else dirty m)
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have ih := ipr_proof_refactor_work_conservation rest
        (fun m => if m = nd.wslot then false else dirty m)
      omega

#print axioms ipr_proof_prefix_xor_digest_splice
#print axioms ipr_proof_dag_cone_sound
#print axioms ipr_proof_splice_n5_rollback_exact
#print axioms ipr_proof_refactor_work_conservation

end IprProofSpliceRepair
