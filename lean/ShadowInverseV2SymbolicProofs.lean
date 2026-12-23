/-
  ShadowInverseV2SymbolicProofs.lean — Pure-Kernel Lean 4.37.1 Formal Spine (Pillar V1 / #1 & #5)
  Symbolic Tri-State (0 / 1 / X) Lazy Wildcard Fiber Collapse over BitVec 64

  Zero Mathlib, zero sorryAx, zero native_decide, zero Lean.ofReduceBool, zero custom axioms.
  Proves:
    1. sym_meet_sound_and_complete:
       Exact Galois intersection: x in gamma(s1) /\ x in gamma(s2) <-> symMeet s1 s2 = some s12 /\ x in gamma(s12).
    2. sym_bwd_and64_complete:
       Universal BitVec 64 symbolic backward completeness for lossy bitmask AND (x &&& m).
    3. sym_bwd_and64_contradiction_empty:
       If symBwdAnd m y = none, the concrete pre-image fiber is provably empty (Garden-of-Eden).
    4. sym_bwd_shr64_complete:
       Universal BitVec 64 symbolic backward completeness for logical right shift (x >>> k).
    5. sym_bwd_shr64_contradiction_empty:
       If symBwdShr k y = none, no concrete x can satisfy (x >>> k) in gamma(y).
    6. sym_bwd_xor64_complete:
       Universal BitVec 64 exact symbolic backward equivalence for XOR (x ^^^ c).
    7. sym_bwd_chain_complete:
       Inductive multi-step symbolic backward completeness across arbitrary AND/SHR/XOR pipelines.
    8. sym_wildcard_cardinality_exact:
       A single 16 B symbolic word with u low wildcard bits embeds all 2^u concrete values injectively.
-/

namespace ShadowInverseV2

/-- 16 B Tri-State Symbolic Word (0, 1, X): bit i is known iff mask[i] = true; else X (don't-care). -/
structure SymWord64 where
  mask : BitVec 64
  val  : BitVec 64
  deriving DecidableEq

/-- Concretization membership: x matches every known bit of s. -/
def memSym (s : SymWord64) (x : BitVec 64) : Prop :=
  (x &&& s.mask) = (s.val &&& s.mask)

/-- O(1) exact symbolic intersection (meet). -/
def symMeet (s1 s2 : SymWord64) : Option SymWord64 :=
  if ((s1.mask &&& s2.mask) &&& (s1.val ^^^ s2.val)) = 0#64 then
    some ⟨s1.mask ||| s2.mask, (s1.val &&& s1.mask) ||| (s2.val &&& s2.mask)⟩
  else
    none

theorem sym_meet_sound_and_complete (s1 s2 : SymWord64) (x : BitVec 64) :
    (memSym s1 x ∧ memSym s2 x) ↔
    (∃ s12 : SymWord64, symMeet s1 s2 = some s12 ∧ memSym s12 x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hcompat : ((s1.mask &&& s2.mask) &&& (s1.val ^^^ s2.val)) = 0#64 := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hb1 : (x &&& s1.mask)[i] = (s1.val &&& s1.mask)[i] := congrArg (fun v => v[i]) h1
      have hb2 : (x &&& s2.mask)[i] = (s2.val &&& s2.mask)[i] := congrArg (fun v => v[i]) h2
      simp only [BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_zero] at hb1 hb2 ⊢
      revert hb1 hb2
      cases s1.mask[i] <;> cases s2.mask[i] <;> cases x[i] <;> cases s1.val[i] <;> cases s2.val[i] <;>
        decide
    refine ⟨⟨s1.mask ||| s2.mask, (s1.val &&& s1.mask) ||| (s2.val &&& s2.mask)⟩, ?_, ?_⟩
    · simp [symMeet, hcompat]
    · unfold memSym
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hb1 : (x &&& s1.mask)[i] = (s1.val &&& s1.mask)[i] := congrArg (fun v => v[i]) h1
      have hb2 : (x &&& s2.mask)[i] = (s2.val &&& s2.mask)[i] := congrArg (fun v => v[i]) h2
      simp only [BitVec.getElem_and, BitVec.getElem_or] at hb1 hb2 ⊢
      revert hb1 hb2
      cases s1.mask[i] <;> cases s2.mask[i] <;> cases x[i] <;> cases s1.val[i] <;> cases s2.val[i] <;>
        decide
  · rintro ⟨s12, hmeet, hm⟩
    unfold symMeet at hmeet
    split at hmeet
    · rename_i hcompat
      injection hmeet with hs12
      subst hs12
      constructor
      · unfold memSym at hm ⊢
        apply BitVec.eq_of_getElem_eq
        intro i hi
        have hbc : ((s1.mask &&& s2.mask) &&& (s1.val ^^^ s2.val))[i] = (0#64)[i] :=
          congrArg (fun v => v[i]) hcompat
        have hbm : (x &&& (s1.mask ||| s2.mask))[i] =
                   (((s1.val &&& s1.mask) ||| (s2.val &&& s2.mask)) &&& (s1.mask ||| s2.mask))[i] :=
          congrArg (fun v => v[i]) hm
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero] at hbc hbm ⊢
        revert hbc hbm
        cases s1.mask[i] <;> cases s2.mask[i] <;> cases x[i] <;> cases s1.val[i] <;> cases s2.val[i] <;>
          decide
      · unfold memSym at hm ⊢
        apply BitVec.eq_of_getElem_eq
        intro i hi
        have hbc : ((s1.mask &&& s2.mask) &&& (s1.val ^^^ s2.val))[i] = (0#64)[i] :=
          congrArg (fun v => v[i]) hcompat
        have hbm : (x &&& (s1.mask ||| s2.mask))[i] =
                   (((s1.val &&& s1.mask) ||| (s2.val &&& s2.mask)) &&& (s1.mask ||| s2.mask))[i] :=
          congrArg (fun v => v[i]) hm
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_zero] at hbc hbm ⊢
        revert hbc hbm
        cases s1.mask[i] <;> cases s2.mask[i] <;> cases x[i] <;> cases s1.val[i] <;> cases s2.val[i] <;>
          decide
    · cases hmeet

/- ============================================================================
   2. Exact Symbolic Backward Transfer Operators (AND, SHR, XOR)
   ============================================================================ -/

/-- Backward symbolic transfer for lossy bitmask AND (x &&& m):
    fails iff y demands a 1 bit where m is 0; otherwise leaves ~m bits as X (don't-care)! -/
def symBwdAnd (m : BitVec 64) (y : SymWord64) : Option SymWord64 :=
  if ((y.mask &&& (~~~m)) &&& y.val) = 0#64 then
    some ⟨y.mask &&& m, y.val &&& m⟩
  else
    none

theorem sym_bwd_and64_complete (m : BitVec 64) (y : SymWord64) (x : BitVec 64)
    (hy : memSym y (x &&& m)) :
    ∃ sx : SymWord64, symBwdAnd m y = some sx ∧ memSym sx x := by
  have hok : ((y.mask &&& (~~~m)) &&& y.val) = 0#64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hb : ((x &&& m) &&& y.mask)[i] = (y.val &&& y.mask)[i] := congrArg (fun v => v[i]) hy
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hb ⊢
    revert hb
    cases x[i] <;> cases m[i] <;> cases y.mask[i] <;> cases y.val[i] <;> decide
  refine ⟨⟨y.mask &&& m, y.val &&& m⟩, ?_, ?_⟩
  · simp [symBwdAnd, hok]
  · unfold memSym
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hb : ((x &&& m) &&& y.mask)[i] = (y.val &&& y.mask)[i] := congrArg (fun v => v[i]) hy
    simp only [BitVec.getElem_and] at hb ⊢
    revert hb
    cases x[i] <;> cases m[i] <;> cases y.mask[i] <;> cases y.val[i] <;> decide

theorem sym_bwd_and64_contradiction_empty (m : BitVec 64) (y : SymWord64)
    (hnone : symBwdAnd m y = none) :
    ∀ x : BitVec 64, ¬ memSym y (x &&& m) := by
  intro x hy
  rcases sym_bwd_and64_complete m y x hy with ⟨sx, hsome, _⟩
  rw [hnone] at hsome
  cases hsome

/-- Backward symbolic transfer for logical right shift (x >>> k), k < 64:
    fails iff top k bits of y demand a known 1; else shifts mask & val left by k (low k bits = X). -/
def topMask64 (k : Nat) : BitVec 64 :=
  ~~~(((1#64 <<< (64 - k)) - 1#64))

def symBwdShr (k : Nat) (y : SymWord64) : Option SymWord64 :=
  if (((y.mask &&& y.val) >>> (64 - k))) = 0#64 then
    some ⟨y.mask <<< k, y.val <<< k⟩
  else
    none

theorem bv64_getLsbD_ge (x : BitVec 64) (idx : Nat) (h : 64 ≤ idx) : x.getLsbD idx = false := by
  have hpow : 2 ^ 64 ≤ 2 ^ idx := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hlt : x.toNat < 2 ^ idx := Nat.lt_of_lt_of_le x.isLt hpow
  exact Nat.testBit_lt_two_pow hlt

theorem sym_bwd_shr64_complete (k : Nat) (hk : k < 64) (y : SymWord64) (x : BitVec 64)
    (hy : memSym y (x >>> k)) :
    ∃ sx : SymWord64, symBwdShr k y = some sx ∧ memSym sx x := by
  have hok : ((y.mask &&& y.val) >>> (64 - k)) = 0#64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getElem_zero]
    by_cases hlt : 64 - k + i < 64
    · have hb : ((x >>> k) &&& y.mask)[64 - k + i] = (y.val &&& y.mask)[64 - k + i] :=
        congrArg (fun v => v[64 - k + i]) hy
      simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight] at hb
      simp only [BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_and]
      have hlsb_zero : x.getLsbD (k + (64 - k + i)) = false :=
        bv64_getLsbD_ge x (k + (64 - k + i)) (by omega)
      rw [hlsb_zero] at hb
      revert hb
      cases y.mask[64 - k + i] <;> cases y.val[64 - k + i] <;> decide
    · exact bv64_getLsbD_ge _ _ (by omega)
  refine ⟨⟨y.mask <<< k, y.val <<< k⟩, ?_, ?_⟩
  · simp [symBwdShr, hok]
  · unfold memSym
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    by_cases hik : i < k
    · simp [hik]
    · have hik_f : decide (i < k) = false := decide_eq_false hik
      have hsub_lt : i - k < 64 := by omega
      have hb : ((x >>> k) &&& y.mask)[i - k] = (y.val &&& y.mask)[i - k] :=
        congrArg (fun v => v[i - k]) hy
      simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight] at hb
      have hk_idx : k + (i - k) = i := by omega
      rw [hk_idx, BitVec.getLsbD_eq_getElem hi] at hb
      simp only [hik_f, Bool.not_false, Bool.true_and]
      revert hb
      cases x[i] <;> cases y.mask[i - k] <;> cases y.val[i - k] <;> decide

theorem sym_bwd_shr64_contradiction_empty (k : Nat) (hk : k < 64) (y : SymWord64)
    (hnone : symBwdShr k y = none) :
    ∀ x : BitVec 64, ¬ memSym y (x >>> k) := by
  intro x hy
  rcases sym_bwd_shr64_complete k hk y x hy with ⟨sx, hsome, _⟩
  rw [hnone] at hsome
  cases hsome

/-- Backward symbolic transfer for bijective XOR (x ^^^ c). -/
def symBwdXor (c : BitVec 64) (y : SymWord64) : SymWord64 :=
  ⟨y.mask, y.val ^^^ c⟩

theorem sym_bwd_xor64_complete (c : BitVec 64) (y : SymWord64) (x : BitVec 64) :
    memSym y (x ^^^ c) ↔ memSym (symBwdXor c y) x := by
  unfold memSym symBwdXor
  constructor <;> intro h
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have hb : ((x ^^^ c) &&& y.mask)[i] = (y.val &&& y.mask)[i] := congrArg (fun v => v[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_xor] at hb ⊢
    revert hb
    cases x[i] <;> cases c[i] <;> cases y.mask[i] <;> cases y.val[i] <;> decide
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have hb : (x &&& y.mask)[i] = ((y.val ^^^ c) &&& y.mask)[i] := congrArg (fun v => v[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_xor] at hb ⊢
    revert hb
    cases x[i] <;> cases c[i] <;> cases y.mask[i] <;> cases y.val[i] <;> decide

/- ============================================================================
   3. Multi-Step Symbolic Chain Completeness & 2^u Wildcard Collapse Cardinality
   ============================================================================ -/

inductive SymOp64 where
  | opAnd (m : BitVec 64)
  | opShr (k : Nat) (hk : k < 64)
  | opXor (c : BitVec 64)

def evalOp64 (op : SymOp64) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .opAnd m   => x &&& m
  | .opShr k _ => x >>> k
  | .opXor c   => x ^^^ c

def symBwdOp64 (op : SymOp64) (y : SymWord64) : Option SymWord64 :=
  match op with
  | .opAnd m   => symBwdAnd m y
  | .opShr k _ => symBwdShr k y
  | .opXor c   => some (symBwdXor c y)

def evalChain64 : List SymOp64 → BitVec 64 → BitVec 64
  | [], x => x
  | op :: rest, x => evalChain64 rest (evalOp64 op x)

def symBwdChain64 : List SymOp64 → SymWord64 → Option SymWord64
  | [], y => some y
  | op :: rest, y =>
      match symBwdChain64 rest y with
      | none => none
      | some mid => symBwdOp64 op mid

theorem sym_bwd_chain_complete (ops : List SymOp64) :
    ∀ (y : SymWord64) (x : BitVec 64),
      memSym y (evalChain64 ops x) →
      ∃ sx : SymWord64, symBwdChain64 ops y = some sx ∧ memSym sx x := by
  induction ops with
  | nil =>
      intro y x hy
      exact ⟨y, rfl, hy⟩
  | cons op rest ih =>
      intro y x hy
      rcases ih y (evalOp64 op x) hy with ⟨mid, hrest, hmid⟩
      simp only [symBwdChain64, hrest]
      cases op with
      | opAnd m =>
          exact sym_bwd_and64_complete m mid x hmid
      | opShr k hk =>
          exact sym_bwd_shr64_complete k hk mid x hmid
      | opXor c =>
          refine ⟨symBwdXor c mid, rfl, ?_⟩
          exact (sym_bwd_xor64_complete c mid x).mp hmid

/-- A single 16 B symbolic word whose low u bits are wildcards (X) embeds all 2^u values injectively. -/
def lowWildcardSym (u : Nat) (base : BitVec 64) : SymWord64 :=
  ⟨(BitVec.allOnes 64) <<< u, base⟩

def fillLowWildcard (u : Nat) (base : BitVec 64) (w : Fin (2 ^ u)) : BitVec 64 :=
  (base &&& ((BitVec.allOnes 64) <<< u)) ||| BitVec.ofNat 64 w.val

theorem sym_wildcard_cardinality_exact (u : Nat) (hu : u ≤ 64) (base : BitVec 64) :
    (∀ w : Fin (2 ^ u), memSym (lowWildcardSym u base) (fillLowWildcard u base w)) ∧
    (∀ w₁ w₂ : Fin (2 ^ u),
      fillLowWildcard u base w₁ = fillLowWildcard u base w₂ → w₁ = w₂) := by
  have hpow_le : 2 ^ u ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  constructor
  · intro w
    unfold memSym lowWildcardSym fillLowWildcard
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_allOnes]
    by_cases hiu : i < u
    · simp [hiu]
    · have hiu_f : decide (i < u) = false := decide_eq_false hiu
      have hw_lt : w.val < 2 ^ u := w.isLt
      have hw_lt64 : w.val < 2 ^ 64 := Nat.lt_of_lt_of_le hw_lt hpow_le
      have hbit0 : (BitVec.ofNat 64 w.val)[i] = false := by
        show (BitVec.ofNat 64 w.val).toNat.testBit i = false
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt64]
        have hge_pow : 2 ^ u ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw_lt hge_pow)
      simp [hiu_f, hbit0]
  · intro w₁ w₂ heq
    have h1_lt64 : w₁.val < 2 ^ 64 := Nat.lt_of_lt_of_le w₁.isLt hpow_le
    have h2_lt64 : w₂.val < 2 ^ 64 := Nat.lt_of_lt_of_le w₂.isLt hpow_le
    have hbv_eq : BitVec.ofNat 64 w₁.val = BitVec.ofNat 64 w₂.val := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      by_cases hiu : i < u
      · have hb := congrArg (fun v => v[i]) heq
        unfold fillLowWildcard at hb
        simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft,
                   hiu, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or] at hb
        exact hb
      · have hge_pow : 2 ^ u ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hb1 : (BitVec.ofNat 64 w₁.val)[i] = false := by
          show (BitVec.ofNat 64 w₁.val).toNat.testBit i = false
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt64]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w₁.isLt hge_pow)
        have hb2 : (BitVec.ofNat 64 w₂.val)[i] = false := by
          show (BitVec.ofNat 64 w₂.val).toNat.testBit i = false
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2_lt64]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w₂.isLt hge_pow)
        rw [hb1, hb2]
    have hnat : (BitVec.ofNat 64 w₁.val).toNat = (BitVec.ofNat 64 w₂.val).toNat :=
      congrArg BitVec.toNat hbv_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt64, Nat.mod_eq_of_lt h2_lt64] at hnat
    exact Fin.ext hnat

end ShadowInverseV2

#print axioms ShadowInverseV2.sym_meet_sound_and_complete
#print axioms ShadowInverseV2.sym_bwd_and64_complete
#print axioms ShadowInverseV2.sym_bwd_and64_contradiction_empty
#print axioms ShadowInverseV2.sym_bwd_shr64_complete
#print axioms ShadowInverseV2.sym_bwd_shr64_contradiction_empty
#print axioms ShadowInverseV2.sym_bwd_xor64_complete
#print axioms ShadowInverseV2.sym_bwd_chain_complete
#print axioms ShadowInverseV2.sym_wildcard_cardinality_exact
