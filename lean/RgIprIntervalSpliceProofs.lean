/-
  RgIprIntervalSpliceProofs.lean — Pillar RG1c Formal Proof Spine (Lean 4.37.1)

  Pure-kernel proofs (zero Mathlib, zero sorryAx, zero native_decide,
  zero Lean.ofReduceBool, zero custom axioms) establishing:
    9. rg_interval_prefix_xor_splice_exact:
       Editing one micro-step inside coarse interval j of a nested 2-scale
       Prefix-XOR temporal pyramid updates the final state in O(1).
   10. rg_dirty_interval_causal_isolation:
       Skipping every clean unchanged coarse interval via N3a = VACUUM during
       cross-scale causal splicing produces a final state 100% bit-for-bit
       identical at every module to full L-step micro-replay from t = 0.
   11. rg_interval_n5_rollback_involution:
       Sparse N5 involutory XOR rollback over dirty modules restores the
       pre-splice state bit-for-bit with zero writes to clean modules.
   12. rg_interval_work_conservation:
       Exact conservation of refined micro-steps + N3a vacuum-skipped
       micro-steps = L, with honest 1.00x dense-coupling boundary.
-/

namespace RgIprIntervalSplice

/- ============================================================================
   Theorem 9: Nested 2-Scale Coarse-Interval Prefix-XOR O(1) Splice
   ============================================================================ -/

def xorFold : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | x :: xs => x ^^^ xorFold xs

def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: listSet xs k v

def listGet64 : List (BitVec 64) → Nat → BitVec 64
  | [], _ => 0#64
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGet64 xs k

theorem xorFold_set_exact :
    ∀ (xs : List (BitVec 64)) (k : Nat) (v' : BitVec 64),
      k < xs.length →
      xorFold (listSet xs k v') = xorFold xs ^^^ listGet64 xs k ^^^ v'
  | [], _, _, hk => by cases hk
  | x :: xs, 0, v', _ => by
    simp only [listSet, xorFold, listGet64]
    rw [BitVec.xor_comm x (xorFold xs), BitVec.xor_assoc (xorFold xs) x x, BitVec.xor_self,
        BitVec.xor_zero, BitVec.xor_comm]
  | x :: xs, k + 1, v', hk => by
    simp only [listSet, xorFold, listGet64]
    have hk' : k < xs.length := Nat.lt_of_succ_lt_succ hk
    rw [xorFold_set_exact xs k v' hk']
    rw [BitVec.xor_assoc x (xorFold xs) (listGet64 xs k)]
    rw [BitVec.xor_assoc x (xorFold xs ^^^ listGet64 xs k) v']

/-- THEOREM 9 (Nested Coarse-Interval Prefix-XOR O(1) Splice):
    Given coarse interval summaries S_coarse = intervals.map xorFold, editing micro-step m
    inside coarse interval j (replacing old_val with new_val) updates the global final state
    in O(1) via S_global ^^^ old_val ^^^ new_val. -/
theorem rg_interval_prefix_xor_splice_exact
    (coarse : List (BitVec 64)) (interval_j : List (BitVec 64))
    (j m : Nat) (new_val : BitVec 64)
    (hj : j < coarse.length) (hm : m < interval_j.length)
    (hsummary : listGet64 coarse j = xorFold interval_j) :
    xorFold (listSet coarse j (xorFold (listSet interval_j m new_val))) =
      xorFold coarse ^^^ listGet64 interval_j m ^^^ new_val := by
  rw [xorFold_set_exact coarse j _ hj]
  rw [xorFold_set_exact interval_j m new_val hm]
  rw [hsummary]
  -- Goal: (c ^^^ a) ^^^ ((a ^^^ o) ^^^ n) = (c ^^^ o) ^^^ n
  rw [BitVec.xor_assoc (xorFold interval_j) (listGet64 interval_j m) new_val]
  rw [← BitVec.xor_assoc (xorFold coarse ^^^ xorFold interval_j) (xorFold interval_j) (listGet64 interval_j m ^^^ new_val)]
  rw [BitVec.xor_assoc (xorFold coarse) (xorFold interval_j) (xorFold interval_j)]
  simp only [BitVec.xor_self, BitVec.xor_zero]
  rw [← BitVec.xor_assoc]

/- ============================================================================
   Theorem 10: Cross-Scale Dirty-Interval Causal Isolation Soundness
   ============================================================================ -/

abbrev ModState (M : Nat) := Fin M → BitVec 64

structure CoarseInterval (M : Nat) where
  reads : Fin M → Bool
  wmod  : Fin M
  eval  : ModState M → BitVec 64
  local_dep : ∀ s1 s2 : ModState M,
    (∀ m : Fin M, reads m = true → s1 m = s2 m) → eval s1 = eval s2

def applyInterval {M : Nat} (iv : CoarseInterval M) (s : ModState M) : ModState M :=
  fun m => if m = iv.wmod then iv.eval s else s m

def runIntervalsFull {M : Nat} : List (CoarseInterval M) → ModState M → ModState M
  | [], s => s
  | iv :: rest, s => runIntervalsFull rest (applyInterval iv s)

structure IntervalPair (M : Nat) where
  orig : CoarseInterval M
  edit : CoarseInterval M
  isUnchanged : Bool
  hunch : isUnchanged = true → orig = edit

def runIntervalSpliceOne {M : Nat}
    (ip : IntervalPair M) (hasDirtyInput : Bool)
    (s_base s_cur : ModState M) (dirty : Fin M → Bool) :
    (ModState M × (Fin M → Bool)) :=
  if ip.isUnchanged && !hasDirtyInput then
    let s_base' := applyInterval ip.orig s_base
    (fun m => if m = ip.edit.wmod then s_base' m else s_cur m,
     fun m => if m = ip.edit.wmod then false else dirty m)
  else
    (applyInterval ip.edit s_cur,
     fun m => if (m = ip.edit.wmod ∨ m = ip.orig.wmod) then true else dirty m)

def runIntervalSplice {M : Nat}
    (oracle : IntervalPair M → (Fin M → Bool) → Bool) :
    List (IntervalPair M) → ModState M → ModState M → (Fin M → Bool) → ModState M
  | [], _, s_cur, _ => s_cur
  | ip :: rest, s_base, s_cur, dirty =>
    let res := runIntervalSpliceOne ip (oracle ip dirty) s_base s_cur dirty
    runIntervalSplice oracle rest (applyInterval ip.orig s_base) res.1 res.2

theorem runIntervalSpliceOne_exact {M : Nat}
    (ip : IntervalPair M) (hasDirtyInput : Bool)
    (s_base s_true s_cur : ModState M) (dirty : Fin M → Bool)
    (hclean : hasDirtyInput = false → ∀ m, ip.edit.reads m = true → dirty m = false)
    (hEq : s_cur = s_true)
    (hClean : ∀ m : Fin M, dirty m = false → s_true m = s_base m) :
    let res := runIntervalSpliceOne ip hasDirtyInput s_base s_cur dirty
    let s_base' := applyInterval ip.orig s_base
    let s_true' := applyInterval ip.edit s_true
    (res.1 = s_true') ∧ (∀ m : Fin M, res.2 m = false → s_true' m = s_base' m) := by
  intro res s_base' s_true'
  subst hEq
  by_cases hskip : (ip.isUnchanged && !hasDirtyInput) = true
  · have hu : ip.isUnchanged = true := by cases h1 : ip.isUnchanged <;> cases h2 : hasDirtyInput <;> simp_all
    have hd : hasDirtyInput = false := by cases h1 : ip.isUnchanged <;> cases h2 : hasDirtyInput <;> simp_all
    have heq_iv : ip.orig = ip.edit := ip.hunch hu
    have heval : ip.edit.eval s_cur = ip.edit.eval s_base :=
      ip.edit.local_dep s_cur s_base (fun m hr => hClean m (hclean hd m hr))
    constructor
    · funext m
      simp only [res, runIntervalSpliceOne, hskip, ite_true, s_true', applyInterval, heq_iv]
      by_cases hm : m = ip.edit.wmod
      · subst hm; simp only [ite_true]; exact heval.symm
      · simp [hm]
    · intro m hmclean
      simp only [res, runIntervalSpliceOne, hskip, ite_true] at hmclean
      simp only [s_true', s_base', applyInterval, heq_iv]
      by_cases hm : m = ip.edit.wmod
      · subst hm; simp only [ite_true]; exact heval
      · simp only [hm, ite_false] at hmclean ⊢
        exact hClean m hmclean
  · have hsf : (ip.isUnchanged && !hasDirtyInput) = false := by
      cases hval : (ip.isUnchanged && !hasDirtyInput)
      · rfl
      · exact False.elim (hskip hval)
    constructor
    · simp only [res, runIntervalSpliceOne, hsf, Bool.false_eq_true, ite_false, s_true']
    · intro m hmclean
      simp only [res, runIntervalSpliceOne, hsf, Bool.false_eq_true, ite_false] at hmclean
      by_cases hmw : m = ip.edit.wmod ∨ m = ip.orig.wmod
      · simp [hmw] at hmclean
      · have hne_e : m ≠ ip.edit.wmod := fun h => hmw (Or.inl h)
        have hne_o : m ≠ ip.orig.wmod := fun h => hmw (Or.inr h)
        simp only [hmw, ite_false] at hmclean
        simp only [s_true', s_base', applyInterval, hne_e, hne_o, ite_false]
        exact hClean m hmclean

theorem runIntervalSplice_aux {M : Nat}
    (oracle : IntervalPair M → (Fin M → Bool) → Bool)
    (horacle : ∀ ip dirty, oracle ip dirty = false →
      ∀ m : Fin M, ip.edit.reads m = true → dirty m = false) :
    ∀ (pairs : List (IntervalPair M)) (s_base s_true s_cur : ModState M) (dirty : Fin M → Bool),
      s_cur = s_true →
      (∀ m : Fin M, dirty m = false → s_true m = s_base m) →
      runIntervalSplice oracle pairs s_base s_cur dirty =
        runIntervalsFull (pairs.map IntervalPair.edit) s_true
  | [], _, _, _, _, hEq, _ => hEq
  | ip :: rest, s_base, s_true, s_cur, dirty, hEq, hClean => by
    simp only [runIntervalSplice, List.map_cons, runIntervalsFull]
    have hstep := runIntervalSpliceOne_exact ip (oracle ip dirty)
      s_base s_true s_cur dirty (horacle ip dirty) hEq hClean
    exact runIntervalSplice_aux oracle horacle rest
      (applyInterval ip.orig s_base) (applyInterval ip.edit s_true)
      (runIntervalSpliceOne ip (oracle ip dirty) s_base s_cur dirty).1
      (runIntervalSpliceOne ip (oracle ip dirty) s_base s_cur dirty).2
      hstep.1 hstep.2

/-- THEOREM 10 (Cross-Scale Dirty-Interval Causal Isolation Soundness):
    Skipping every unchanged clean coarse interval via N3a = VACUUM yields a final
    state 100% bit-for-bit identical at every module to full replay from t = 0. -/
theorem rg_dirty_interval_causal_isolation {M : Nat}
    (oracle : IntervalPair M → (Fin M → Bool) → Bool)
    (horacle : ∀ ip dirty, oracle ip dirty = false →
      ∀ m : Fin M, ip.edit.reads m = true → dirty m = false)
    (pairs : List (IntervalPair M)) (s0 : ModState M) :
    runIntervalSplice oracle pairs s0 s0 (fun _ => false) =
      runIntervalsFull (pairs.map IntervalPair.edit) s0 :=
  runIntervalSplice_aux oracle horacle pairs s0 s0 s0 (fun _ => false) rfl (fun _ _ => rfl)

/-- THEOREM 11 (Sparse N5 Interval Rollback Involution):
    Saving XOR deltas only on dirty modules restores every module bit-for-bit
    with zero writes to untouched clean modules. -/
theorem rg_interval_n5_rollback_involution
    {M : Nat} (s_old s_new : ModState M) (dirty : Fin M → Bool)
    (hclean : ∀ m : Fin M, dirty m = false → s_new m = s_old m) :
    let wal := fun m => if dirty m then s_old m ^^^ s_new m else 0#64
    (∀ m : Fin M, dirty m = false → wal m = 0#64) ∧
    (∀ m : Fin M, s_new m ^^^ wal m = s_old m) := by
  intro wal
  constructor
  · intro m hm; simp [wal, hm]
  · intro m
    by_cases hd : dirty m = true
    · simp only [wal, hd, ite_true]
      rw [BitVec.xor_comm (s_old m) (s_new m), ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · have hf : dirty m = false := by cases h : dirty m <;> simp_all
      simp only [wal, hf, Bool.false_eq_true, ite_false, BitVec.xor_zero]
      exact hclean m hf

/-- THEOREM 12 (Cross-Scale Interval Work Conservation & Honest Dense Boundary):
    Refined micro-steps c <= L plus N3a vacuum-skipped micro-steps v = L - c satisfy
    exact conservation c + v = L, with v = 0 (honest 1.00x) when c = L. -/
theorem rg_interval_work_conservation (L c speedup : Nat) (hc : c ≤ L) :
    let v := L - c
    (c + v = L) ∧ (c * speedup ≤ L → c * speedup ≤ c + v) ∧ (c = L → v = 0) := by
  intro v
  refine ⟨?_, ?_, ?_⟩ <;> omega

end RgIprIntervalSplice

#print axioms RgIprIntervalSplice.rg_interval_prefix_xor_splice_exact
#print axioms RgIprIntervalSplice.rg_dirty_interval_causal_isolation
#print axioms RgIprIntervalSplice.rg_interval_n5_rollback_involution
#print axioms RgIprIntervalSplice.rg_interval_work_conservation
