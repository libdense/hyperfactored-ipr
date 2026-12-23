/-
  IprProofSynthesizedTheorems.lean
  AUTO-CRYSTALLIZED IN COLD STAGE from bare-silicon C11/CUDA witnesses (`ipr_proof_witnesses.bin`).
  Contains 64 machine-synthesized equational theorems (32 Non-Abelian Heisenberg + 32 BitVec 64)
  proved by explicit step-by-step term-mode Eq.trans / Eq.symm chains.
  Zero unproved axioms and zero brute-force tactics.
-/

namespace IprProofSynthesized

/- ============================================================================
   Domain A: Non-Abelian Heisenberg Group H_3(Z_{2^64})
   ============================================================================ -/

structure HState where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64

inductive HGen where
  | X | Xi | Y | Yi | Z | Zi

def evalHGen : HGen → HState → HState
  | HGen.X,  s => { a := s.a + 1#64, b := s.b, c := s.c }
  | HGen.Xi, s => { a := s.a - 1#64, b := s.b, c := s.c }
  | HGen.Y,  s => { a := s.a, b := s.b + 1#64, c := s.c + s.a }
  | HGen.Yi, s => { a := s.a, b := s.b - 1#64, c := s.c - s.a }
  | HGen.Z,  s => { a := s.a, b := s.b, c := s.c + 1#64 }
  | HGen.Zi, s => { a := s.a, b := s.b, c := s.c - 1#64 }

def evalHWord : List HGen → HState → HState
  | [], s => s
  | g :: gs, s => evalHWord gs (evalHGen g s)

theorem evalHWord_append : ∀ (w1 w2 : List HGen) (s : HState),
    evalHWord (w1 ++ w2) s = evalHWord w2 (evalHWord w1 s)
  | [], _, _ => rfl
  | g :: gs, w2, s => evalHWord_append gs w2 (evalHGen g s)

theorem evalH_splice (pre mid mid' suf : List HGen)
    (h : ∀ s : HState, evalHWord mid s = evalHWord mid' s) (s : HState) :
    evalHWord (pre ++ (mid ++ suf)) s = evalHWord (pre ++ (mid' ++ suf)) s :=
  Eq.trans (evalHWord_append pre (mid ++ suf) s)
    (Eq.trans (evalHWord_append mid suf (evalHWord pre s))
      (Eq.trans (congrArg (evalHWord suf) (h (evalHWord pre s)))
        (Eq.trans (Eq.symm (evalHWord_append mid' suf (evalHWord pre s)))
          (Eq.symm (evalHWord_append pre (mid' ++ suf) s)))))

private theorem bv_add_sub_cancel (x y : BitVec 64) : (x + y) - y = x :=
  BitVec.add_sub_cancel x y

private theorem bv_sub_add_cancel (x y : BitVec 64) : (x - y) + y = x :=
  BitVec.sub_add_cancel x y

private theorem bv_sub_add_eq (c a : BitVec 64) : c - (a + 1#64) = (c - a) - 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv_sub_sub_eq (c a : BitVec 64) : c - (a - 1#64) = (c - a) + 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
      BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv_add_sub_assoc (c a : BitVec 64) : c + (a - 1#64) = (c + a) - 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem heis_ax_0 (s : HState) : evalHWord [HGen.X, HGen.Xi] s = evalHWord [] s :=
  congrArg (fun x => HState.mk x s.b s.c) (bv_add_sub_cancel s.a 1#64)

private theorem heis_ax_1 (s : HState) : evalHWord [HGen.Xi, HGen.X] s = evalHWord [] s :=
  congrArg (fun x => HState.mk x s.b s.c) (bv_sub_add_cancel s.a 1#64)

private theorem heis_ax_2 (s : HState) : evalHWord [HGen.Y, HGen.Yi] s = evalHWord [] s :=
  Eq.trans (congrArg (fun nb => HState.mk s.a nb ((s.c + s.a) - s.a)) (bv_add_sub_cancel s.b 1#64))
           (congrArg (fun nc => HState.mk s.a s.b nc) (bv_add_sub_cancel s.c s.a))

private theorem heis_ax_3 (s : HState) : evalHWord [HGen.Yi, HGen.Y] s = evalHWord [] s :=
  Eq.trans (congrArg (fun nb => HState.mk s.a nb ((s.c - s.a) + s.a)) (bv_sub_add_cancel s.b 1#64))
           (congrArg (fun nc => HState.mk s.a s.b nc) (bv_sub_add_cancel s.c s.a))

private theorem heis_ax_4 (s : HState) : evalHWord [HGen.Z, HGen.Zi] s = evalHWord [] s :=
  congrArg (fun nc => HState.mk s.a s.b nc) (bv_add_sub_cancel s.c 1#64)

private theorem heis_ax_5 (s : HState) : evalHWord [HGen.Zi, HGen.Z] s = evalHWord [] s :=
  congrArg (fun nc => HState.mk s.a s.b nc) (bv_sub_add_cancel s.c 1#64)

private theorem heis_ax_6 (s : HState) :
    evalHWord [HGen.X, HGen.Y] s = evalHWord [HGen.Y, HGen.X, HGen.Z] s :=
  congrArg (fun nc => HState.mk (s.a + 1#64) (s.b + 1#64) nc) (Eq.symm (BitVec.add_assoc s.c s.a 1#64))

private theorem heis_ax_7 (s : HState) :
    evalHWord [HGen.Xi, HGen.Y] s = evalHWord [HGen.Y, HGen.Xi, HGen.Zi] s :=
  congrArg (fun nc => HState.mk (s.a - 1#64) (s.b + 1#64) nc) (bv_add_sub_assoc s.c s.a)

private theorem heis_ax_8 (s : HState) :
    evalHWord [HGen.X, HGen.Yi] s = evalHWord [HGen.Yi, HGen.X, HGen.Zi] s :=
  congrArg (fun nc => HState.mk (s.a + 1#64) (s.b - 1#64) nc) (bv_sub_add_eq s.c s.a)

private theorem heis_ax_9 (s : HState) :
    evalHWord [HGen.Xi, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Z] s :=
  congrArg (fun nc => HState.mk (s.a - 1#64) (s.b - 1#64) nc) (bv_sub_sub_eq s.c s.a)

private theorem heis_ax_10 (s : HState) : evalHWord [HGen.Z, HGen.X] s = evalHWord [HGen.X, HGen.Z] s := rfl

private theorem heis_ax_11 (s : HState) : evalHWord [HGen.Z, HGen.Y] s = evalHWord [HGen.Y, HGen.Z] s :=
  congrArg (fun nc => HState.mk s.a (s.b + 1#64) nc)
    (Eq.trans (BitVec.add_assoc s.c 1#64 s.a)
      (Eq.trans (congrArg (fun t => s.c + t) (BitVec.add_comm 1#64 s.a))
        (Eq.symm (BitVec.add_assoc s.c s.a 1#64))))

private theorem heis_ax_12 (s : HState) : evalHWord [HGen.Zi, HGen.X] s = evalHWord [HGen.X, HGen.Zi] s := rfl

private theorem heis_ax_13 (s : HState) : evalHWord [HGen.Zi, HGen.Y] s = evalHWord [HGen.Y, HGen.Zi] s := by
  have hc : (s.c - 1#64) + s.a = (s.c + s.a) - 1#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_comm (-1#64) s.a, ← BitVec.add_assoc]
  exact congrArg (fun nc => HState.mk s.a (s.b + 1#64) nc) hc

/- ============================================================================
   Domain B: BitVec 64 Reversible CNOT + Two's-Complement + XOR-Swap Circuits
   ============================================================================ -/

structure BState where
  x : BitVec 64
  y : BitVec 64
  z : BitVec 64

inductive BGate where
  | B0 | B1 | B2 | B3 | B4 | B5 | B6 | B7

def evalBGate : BGate → BState → BState
  | BGate.B0, s => { x := s.x ^^^ s.y, y := s.y, z := s.z }
  | BGate.B1, s => { x := s.x, y := s.y ^^^ s.z, z := s.z }
  | BGate.B2, s => { x := s.x ^^^ s.z, y := s.y, z := s.z }
  | BGate.B3, s => { x := ~~~s.x, y := s.y, z := s.z }
  | BGate.B4, s => { x := s.x, y := s.y, z := ~~~s.z }
  | BGate.B5, s => { x := s.x + 1#64, y := s.y, z := s.z }
  | BGate.B6, s => { x := s.x - 1#64, y := s.y, z := s.z }
  | BGate.B7, s => { x := s.x, y := s.y ^^^ s.x, z := s.z }

def evalBWord : List BGate → BState → BState
  | [], s => s
  | g :: gs, s => evalBWord gs (evalBGate g s)

theorem evalBWord_append : ∀ (w1 w2 : List BGate) (s : BState),
    evalBWord (w1 ++ w2) s = evalBWord w2 (evalBWord w1 s)
  | [], _, _ => rfl
  | g :: gs, w2, s => evalBWord_append gs w2 (evalBGate g s)

theorem evalB_splice (pre mid mid' suf : List BGate)
    (h : ∀ s : BState, evalBWord mid s = evalBWord mid' s) (s : BState) :
    evalBWord (pre ++ (mid ++ suf)) s = evalBWord (pre ++ (mid' ++ suf)) s :=
  Eq.trans (evalBWord_append pre (mid ++ suf) s)
    (Eq.trans (evalBWord_append mid suf (evalBWord pre s))
      (Eq.trans (congrArg (evalBWord suf) (h (evalBWord pre s)))
        (Eq.trans (Eq.symm (evalBWord_append mid' suf (evalBWord pre s)))
          (Eq.symm (evalBWord_append pre (mid' ++ suf) s)))))

private theorem bv_xor_cancel_r (a b : BitVec 64) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv_not_xor_l (a b : BitVec 64) : ~~~(a ^^^ b) = (~~~a) ^^^ b := by
  rw [← @BitVec.xor_allOnes 64 (a ^^^ b), ← @BitVec.xor_allOnes 64 a,
      BitVec.xor_comm (a ^^^ b) (BitVec.allOnes 64),
      ← BitVec.xor_assoc, BitVec.xor_comm (BitVec.allOnes 64) a]

private theorem bv_not_xor_r (a b : BitVec 64) : a ^^^ (~~~b) = ~~~(a ^^^ b) := by
  rw [← @BitVec.xor_allOnes 64 b, ← @BitVec.xor_allOnes 64 (a ^^^ b), ← BitVec.xor_assoc]

private theorem bv_not_add1_not (x : BitVec 64) : ~~~((~~~x) + 1#64) = x - 1#64 := by
  have hneg : ~~~x + 1#64 = -x := Eq.symm (BitVec.neg_eq_not_add x)
  rw [hneg]
  have hnot_neg : ~~~(-x) = x - 1#64 := by
    have h1 : ~~~(-x) + 1#64 = -(-x) := Eq.symm (BitVec.neg_eq_not_add (-x))
    rw [BitVec.neg_neg] at h1
    have h2 := congrArg (fun t => t - 1#64) h1
    rw [bv_add_sub_cancel] at h2
    exact h2
  exact hnot_neg

private theorem bv_ax_0 (s : BState) : evalBWord [BGate.B0, BGate.B0] s = evalBWord [] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_xor_cancel_r s.x s.y)

private theorem bv_ax_1 (s : BState) : evalBWord [BGate.B1, BGate.B1] s = evalBWord [] s :=
  congrArg (fun ny => BState.mk s.x ny s.z) (bv_xor_cancel_r s.y s.z)

private theorem bv_ax_2 (s : BState) : evalBWord [BGate.B2, BGate.B2] s = evalBWord [] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_xor_cancel_r s.x s.z)

private theorem bv_ax_3 (s : BState) : evalBWord [BGate.B3, BGate.B3] s = evalBWord [] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (@BitVec.not_not 64 s.x)

private theorem bv_ax_4 (s : BState) : evalBWord [BGate.B4, BGate.B4] s = evalBWord [] s :=
  congrArg (fun nz => BState.mk s.x s.y nz) (@BitVec.not_not 64 s.z)

private theorem bv_ax_5 (s : BState) : evalBWord [BGate.B7, BGate.B7] s = evalBWord [] s :=
  congrArg (fun ny => BState.mk s.x ny s.z) (bv_xor_cancel_r s.y s.x)

private theorem bv_ax_6 (s : BState) : evalBWord [BGate.B5, BGate.B6] s = evalBWord [] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_add_sub_cancel s.x 1#64)

private theorem bv_ax_7 (s : BState) : evalBWord [BGate.B6, BGate.B5] s = evalBWord [] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_sub_add_cancel s.x 1#64)

private theorem bv_ax_8 (s : BState) : evalBWord [BGate.B0, BGate.B2] s = evalBWord [BGate.B2, BGate.B0] s := by
  have hx : (s.x ^^^ s.y) ^^^ s.z = (s.x ^^^ s.z) ^^^ s.y := by
    rw [BitVec.xor_assoc, BitVec.xor_comm s.y s.z, ← BitVec.xor_assoc]
  exact congrArg (fun nx => BState.mk nx s.y s.z) hx

private theorem bv_ax_9 (s : BState) : evalBWord [BGate.B0, BGate.B3] s = evalBWord [BGate.B3, BGate.B0] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_not_xor_l s.x s.y)

private theorem bv_ax_10 (s : BState) : evalBWord [BGate.B2, BGate.B3] s = evalBWord [BGate.B3, BGate.B2] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_not_xor_l s.x s.z)

private theorem bv_ax_11 (s : BState) : evalBWord [BGate.B0, BGate.B4] s = evalBWord [BGate.B4, BGate.B0] s := rfl
private theorem bv_ax_12 (s : BState) : evalBWord [BGate.B3, BGate.B4] s = evalBWord [BGate.B4, BGate.B3] s := rfl
private theorem bv_ax_13 (s : BState) : evalBWord [BGate.B1, BGate.B3] s = evalBWord [BGate.B3, BGate.B1] s := rfl

private theorem bv_ax_14 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0] s = evalBWord [BGate.B2, BGate.B1] s := by
  have hx : (s.x ^^^ s.y) ^^^ (s.y ^^^ s.z) = s.x ^^^ s.z := by
    rw [← BitVec.xor_assoc, BitVec.xor_assoc s.x s.y s.y, BitVec.xor_self, BitVec.xor_zero]
  exact congrArg (fun nx => BState.mk nx (s.y ^^^ s.z) s.z) hx

private theorem bv_ax_15 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3] s = evalBWord [BGate.B6] s :=
  congrArg (fun nx => BState.mk nx s.y s.z) (bv_not_add1_not s.x)

private theorem bv_ax_16 (s : BState) :
    evalBWord [BGate.B4, BGate.B2] s = evalBWord [BGate.B2, BGate.B4, BGate.B3] s :=
  congrArg (fun nx => BState.mk nx s.y (~~~s.z)) (bv_not_xor_r s.x s.z)

private theorem bv_ax_17 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0] s = evalBWord [BGate.B7, BGate.B0, BGate.B7] s := by
  have hx1 : (s.x ^^^ s.y) ^^^ (s.y ^^^ (s.x ^^^ s.y)) = s.y := by
    rw [BitVec.xor_comm s.x s.y, ← BitVec.xor_assoc s.y s.y s.x, BitVec.xor_self, BitVec.zero_xor,
        BitVec.xor_comm s.y s.x, BitVec.xor_comm (s.x ^^^ s.y) s.x,
        ← BitVec.xor_assoc s.x s.x s.y, BitVec.xor_self, BitVec.zero_xor]
  have hy1 : s.y ^^^ (s.x ^^^ s.y) = s.x := by
    rw [BitVec.xor_comm s.x s.y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have hx2 : s.x ^^^ (s.y ^^^ s.x) = s.y := by
    rw [BitVec.xor_comm s.y s.x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have hy2 : (s.y ^^^ s.x) ^^^ (s.x ^^^ (s.y ^^^ s.x)) = s.x := by
    rw [hx2, BitVec.xor_comm s.y s.x, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact Eq.trans (congrArg (fun nx => BState.mk nx (s.y ^^^ (s.x ^^^ s.y)) s.z) hx1)
    (Eq.trans (congrArg (fun ny => BState.mk s.y ny s.z) hy1)
      (Eq.symm (Eq.trans (congrArg (fun nx => BState.mk nx ((s.y ^^^ s.x) ^^^ (s.x ^^^ (s.y ^^^ s.x))) s.z) hx2)
        (congrArg (fun ny => BState.mk s.y ny s.z) hy2))))

/- ============================================================================
   64 Machine-Synthesized Theorems (Explicit Tactic-Free Term-Mode Proofs!)
   ============================================================================ -/

theorem ipr_proof_heis_00 (s : HState) :
    evalHWord [HGen.Yi, HGen.Xi, HGen.Xi, HGen.Yi, HGen.X, HGen.Y] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Yi, HGen.Xi, HGen.Z, HGen.Y, HGen.X, HGen.Z] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.Xi] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.X, HGen.Y] heis_ax_9 s) ((evalH_splice [HGen.Yi, HGen.Xi, HGen.Yi, HGen.Xi, HGen.Z] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [] heis_ax_6 s))

theorem ipr_proof_heis_01 (s : HState) :
    evalHWord [HGen.Xi, HGen.Xi, HGen.Y, HGen.Yi, HGen.Y, HGen.Y, HGen.Y] s = evalHWord [HGen.Y, HGen.Xi, HGen.Zi, HGen.Xi, HGen.Zi, HGen.Y, HGen.Y] s :=
  Eq.trans (evalH_splice [HGen.Xi, HGen.Xi] [HGen.Y, HGen.Yi] [] [HGen.Y, HGen.Y, HGen.Y] heis_ax_2 s) (Eq.trans (evalH_splice [HGen.Xi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Y, HGen.Y] heis_ax_7 s) ((evalH_splice [] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Xi, HGen.Zi, HGen.Y, HGen.Y] heis_ax_7 s)))

theorem ipr_proof_heis_02 (s : HState) :
    evalHWord [HGen.Xi, HGen.Yi, HGen.Xi, HGen.X, HGen.Yi, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Z, HGen.Xi, HGen.Yi, HGen.X, HGen.Zi, HGen.Yi] s :=
  Eq.trans (evalH_splice [] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.Xi, HGen.X, HGen.Yi, HGen.Yi] heis_ax_9 s) ((evalH_splice [HGen.Yi, HGen.Xi, HGen.Z, HGen.Xi] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.Yi] heis_ax_8 s))

theorem ipr_proof_heis_03 (s : HState) :
    evalHWord [HGen.X, HGen.Yi, HGen.Y, HGen.X, HGen.X, HGen.X, HGen.Y] s = evalHWord [HGen.Yi, HGen.Zi, HGen.X, HGen.Y, HGen.X, HGen.X, HGen.X, HGen.Y] s :=
  Eq.trans (evalH_splice [] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.Y, HGen.X, HGen.X, HGen.X, HGen.Y] heis_ax_8 s) ((evalH_splice [HGen.Yi] [HGen.X, HGen.Zi] [HGen.Zi, HGen.X] [HGen.Y, HGen.X, HGen.X, HGen.X, HGen.Y] (fun t => Eq.symm (heis_ax_12 t)) s))

theorem ipr_proof_heis_04 (s : HState) :
    evalHWord [HGen.Yi, HGen.X, HGen.X, HGen.X, HGen.Xi, HGen.Xi] s = evalHWord [HGen.Yi, HGen.X] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.X, HGen.X] [HGen.X, HGen.Xi] [] [HGen.Xi] heis_ax_0 s) ((evalH_splice [HGen.Yi, HGen.X] [HGen.X, HGen.Xi] [] [] heis_ax_0 s))

theorem ipr_proof_heis_05 (s : HState) :
    evalHWord [HGen.X, HGen.Xi, HGen.Xi, HGen.Xi, HGen.X, HGen.Y, HGen.Y] s = evalHWord [HGen.Xi, HGen.Xi, HGen.Y, HGen.X, HGen.Z, HGen.Y] s :=
  Eq.trans (evalH_splice [] [HGen.X, HGen.Xi] [] [HGen.Xi, HGen.Xi, HGen.X, HGen.Y, HGen.Y] heis_ax_0 s) ((evalH_splice [HGen.Xi, HGen.Xi] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y] heis_ax_6 s))

theorem ipr_proof_heis_06 (s : HState) :
    evalHWord [HGen.X, HGen.Y, HGen.X, HGen.Y, HGen.Y] s = evalHWord [HGen.Y, HGen.X, HGen.Z, HGen.Y, HGen.X, HGen.Z, HGen.Y] s :=
  Eq.trans (evalH_splice [HGen.X, HGen.Y] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y] heis_ax_6 s) ((evalH_splice [] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y, HGen.X, HGen.Z, HGen.Y] heis_ax_6 s))

theorem ipr_proof_heis_07 (s : HState) :
    evalHWord [HGen.X, HGen.Xi, HGen.Yi, HGen.Xi, HGen.Y, HGen.Xi, HGen.Yi] s = evalHWord [HGen.X, HGen.Yi, HGen.Xi, HGen.Y, HGen.Z, HGen.Xi, HGen.Zi, HGen.Xi, HGen.Yi] s :=
  Eq.trans (evalH_splice [HGen.X] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.Xi, HGen.Y, HGen.Xi, HGen.Yi] heis_ax_9 s) (Eq.trans (evalH_splice [HGen.X, HGen.Yi, HGen.Xi, HGen.Z] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Xi, HGen.Yi] heis_ax_7 s) ((evalH_splice [HGen.X, HGen.Yi, HGen.Xi] [HGen.Z, HGen.Y] [HGen.Y, HGen.Z] [HGen.Xi, HGen.Zi, HGen.Xi, HGen.Yi] heis_ax_11 s)))

theorem ipr_proof_heis_08 (s : HState) :
    evalHWord [HGen.Xi, HGen.X, HGen.Xi, HGen.Xi, HGen.Yi, HGen.Xi] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Z, HGen.Xi, HGen.Z, HGen.Xi] s :=
  Eq.trans (evalH_splice [HGen.Xi] [HGen.X, HGen.Xi] [] [HGen.Xi, HGen.Yi, HGen.Xi] heis_ax_0 s) (Eq.trans (evalH_splice [HGen.Xi] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.Xi] heis_ax_9 s) ((evalH_splice [] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.Xi, HGen.Z, HGen.Xi] heis_ax_9 s)))

theorem ipr_proof_heis_09 (s : HState) :
    evalHWord [HGen.Yi, HGen.Yi, HGen.Y, HGen.X, HGen.X, HGen.Xi, HGen.Xi] s = evalHWord [HGen.Yi, HGen.X, HGen.Xi] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.Yi, HGen.Y, HGen.X] [HGen.X, HGen.Xi] [] [HGen.Xi] heis_ax_0 s) ((evalH_splice [HGen.Yi] [HGen.Yi, HGen.Y] [] [HGen.X, HGen.Xi] heis_ax_3 s))

theorem ipr_proof_heis_10 (s : HState) :
    evalHWord [HGen.X, HGen.Y, HGen.X, HGen.Y, HGen.Y] s = evalHWord [HGen.Y, HGen.X, HGen.Z, HGen.Y, HGen.X, HGen.Z, HGen.Y] s :=
  Eq.trans (evalH_splice [HGen.X, HGen.Y] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y] heis_ax_6 s) ((evalH_splice [] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y, HGen.X, HGen.Z, HGen.Y] heis_ax_6 s))

theorem ipr_proof_heis_11 (s : HState) :
    evalHWord [HGen.Yi, HGen.Yi, HGen.Xi, HGen.Xi, HGen.Y, HGen.Xi, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Yi, HGen.Y, HGen.Xi, HGen.Zi, HGen.Xi, HGen.Zi, HGen.Xi, HGen.Yi] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.Yi, HGen.Xi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Xi, HGen.Yi] heis_ax_7 s) ((evalH_splice [HGen.Yi, HGen.Yi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Xi, HGen.Zi, HGen.Xi, HGen.Yi] heis_ax_7 s))

theorem ipr_proof_heis_12 (s : HState) :
    evalHWord [HGen.Xi, HGen.X, HGen.Yi, HGen.X, HGen.Yi, HGen.Y] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Z, HGen.X, HGen.Zi, HGen.X, HGen.Yi, HGen.Y] s :=
  Eq.trans (evalH_splice [HGen.Xi] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.X, HGen.Yi, HGen.Y] heis_ax_8 s) ((evalH_splice [] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.X, HGen.Zi, HGen.X, HGen.Yi, HGen.Y] heis_ax_9 s))

theorem ipr_proof_heis_13 (s : HState) :
    evalHWord [HGen.Yi, HGen.Xi, HGen.X, HGen.Y, HGen.X, HGen.X, HGen.Y] s = evalHWord [HGen.Yi, HGen.Y, HGen.Xi, HGen.X, HGen.Zi, HGen.Z, HGen.Y, HGen.X, HGen.Z, HGen.X, HGen.Z] s :=
  Eq.trans (evalH_splice [HGen.Yi] [HGen.Xi, HGen.X] [] [HGen.Y, HGen.X, HGen.X, HGen.Y] heis_ax_1 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Y, HGen.X] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [] heis_ax_6 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Y] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.X, HGen.Z] heis_ax_6 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Y] [] [HGen.Zi, HGen.Z] [HGen.Y, HGen.X, HGen.Z, HGen.X, HGen.Z] (fun t => Eq.symm (heis_ax_5 t)) s) ((evalH_splice [HGen.Yi, HGen.Y] [] [HGen.Xi, HGen.X] [HGen.Zi, HGen.Z, HGen.Y, HGen.X, HGen.Z, HGen.X, HGen.Z] (fun t => Eq.symm (heis_ax_1 t)) s)))))

theorem ipr_proof_heis_14 (s : HState) :
    evalHWord [HGen.Yi, HGen.Yi, HGen.X, HGen.X, HGen.Y, HGen.X] s = evalHWord [HGen.Yi, HGen.Yi, HGen.Y, HGen.X, HGen.X, HGen.Z, HGen.X, HGen.Z] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.Yi, HGen.X] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.X] heis_ax_6 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Yi, HGen.X, HGen.Y, HGen.X] [HGen.Z, HGen.X] [HGen.X, HGen.Z] [] heis_ax_10 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Yi] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.X, HGen.X, HGen.Z] heis_ax_6 s) ((evalH_splice [HGen.Yi, HGen.Yi, HGen.Y, HGen.X] [HGen.Z, HGen.X] [HGen.X, HGen.Z] [HGen.X, HGen.Z] heis_ax_10 s))))

theorem ipr_proof_heis_15 (s : HState) :
    evalHWord [HGen.Yi, HGen.X, HGen.Y, HGen.Yi, HGen.Y, HGen.Y, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Z, HGen.Y, HGen.X, HGen.Y, HGen.Yi] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.X] [HGen.Y, HGen.Yi] [] [HGen.Y, HGen.Y, HGen.Yi] heis_ax_2 s) (Eq.trans (evalH_splice [HGen.Yi] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y, HGen.Yi] heis_ax_6 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Y] [HGen.X, HGen.Z] [HGen.Z, HGen.X] [HGen.Y, HGen.Yi] (fun t => Eq.symm (heis_ax_10 t)) s) ((evalH_splice [HGen.Yi] [HGen.Y, HGen.Z] [HGen.Z, HGen.Y] [HGen.X, HGen.Y, HGen.Yi] (fun t => Eq.symm (heis_ax_11 t)) s))))

theorem ipr_proof_heis_16 (s : HState) :
    evalHWord [HGen.Y, HGen.Xi, HGen.Yi, HGen.Yi, HGen.Xi, HGen.X] s = evalHWord [HGen.Y, HGen.Yi, HGen.Xi, HGen.Z, HGen.Yi] s :=
  Eq.trans (evalH_splice [HGen.Y, HGen.Xi, HGen.Yi, HGen.Yi] [HGen.Xi, HGen.X] [] [] heis_ax_1 s) ((evalH_splice [HGen.Y] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.Yi] heis_ax_9 s))

theorem ipr_proof_heis_17 (s : HState) :
    evalHWord [HGen.Xi, HGen.Yi, HGen.Y, HGen.X, HGen.Yi, HGen.Yi, HGen.Y] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Y, HGen.Z, HGen.Yi, HGen.Zi, HGen.X, HGen.Yi, HGen.Y] s :=
  Eq.trans (evalH_splice [HGen.Xi, HGen.Yi, HGen.Y] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.Yi, HGen.Y] heis_ax_8 s) (Eq.trans (evalH_splice [] [HGen.Xi, HGen.Yi] [HGen.Yi, HGen.Xi, HGen.Z] [HGen.Y, HGen.Yi, HGen.X, HGen.Zi, HGen.Yi, HGen.Y] heis_ax_9 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.Xi, HGen.Z, HGen.Y, HGen.Yi] [HGen.X, HGen.Zi] [HGen.Zi, HGen.X] [HGen.Yi, HGen.Y] (fun t => Eq.symm (heis_ax_12 t)) s) ((evalH_splice [HGen.Yi, HGen.Xi] [HGen.Z, HGen.Y] [HGen.Y, HGen.Z] [HGen.Yi, HGen.Zi, HGen.X, HGen.Yi, HGen.Y] heis_ax_11 s))))

theorem ipr_proof_heis_18 (s : HState) :
    evalHWord [HGen.Yi, HGen.Yi, HGen.Xi, HGen.Xi, HGen.Y, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Yi, HGen.Y, HGen.Xi, HGen.Zi, HGen.Xi, HGen.Zi, HGen.Yi] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.Yi, HGen.Xi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Yi] heis_ax_7 s) ((evalH_splice [HGen.Yi, HGen.Yi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Xi, HGen.Zi, HGen.Yi] heis_ax_7 s))

theorem ipr_proof_heis_19 (s : HState) :
    evalHWord [HGen.X, HGen.Yi, HGen.X, HGen.Yi, HGen.X, HGen.Xi, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Zi, HGen.X, HGen.Yi, HGen.X, HGen.Zi, HGen.X, HGen.Xi, HGen.Yi] s :=
  Eq.trans (evalH_splice [] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.X, HGen.Yi, HGen.X, HGen.Xi, HGen.Yi] heis_ax_8 s) (Eq.trans (evalH_splice [HGen.Yi] [HGen.X, HGen.Zi] [HGen.Zi, HGen.X] [HGen.X, HGen.Yi, HGen.X, HGen.Xi, HGen.Yi] (fun t => Eq.symm (heis_ax_12 t)) s) ((evalH_splice [HGen.Yi, HGen.Zi, HGen.X] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.X, HGen.Xi, HGen.Yi] heis_ax_8 s)))

theorem ipr_proof_heis_20 (s : HState) :
    evalHWord [HGen.Y, HGen.Xi, HGen.X, HGen.Yi, HGen.Xi, HGen.X] s = evalHWord [HGen.Y, HGen.Xi, HGen.Yi, HGen.Zi, HGen.X, HGen.Xi, HGen.X] s :=
  Eq.trans (evalH_splice [HGen.Y, HGen.Xi] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.Xi, HGen.X] heis_ax_8 s) ((evalH_splice [HGen.Y, HGen.Xi, HGen.Yi] [HGen.X, HGen.Zi] [HGen.Zi, HGen.X] [HGen.Xi, HGen.X] (fun t => Eq.symm (heis_ax_12 t)) s))

theorem ipr_proof_heis_21 (s : HState) :
    evalHWord [HGen.Y, HGen.Xi, HGen.Xi, HGen.Y, HGen.X, HGen.Y, HGen.X] s = evalHWord [HGen.Y, HGen.Xi, HGen.Y, HGen.Xi, HGen.Zi, HGen.Y, HGen.X, HGen.Z, HGen.X] s :=
  Eq.trans (evalH_splice [HGen.Y, HGen.Xi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.X, HGen.Y, HGen.X] heis_ax_7 s) ((evalH_splice [HGen.Y, HGen.Xi, HGen.Y, HGen.Xi, HGen.Zi] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.X] heis_ax_6 s))

theorem ipr_proof_heis_22 (s : HState) :
    evalHWord [HGen.Y, HGen.Yi, HGen.Xi, HGen.Y, HGen.Xi, HGen.X] s = evalHWord [HGen.Y, HGen.Xi, HGen.Zi, HGen.Xi, HGen.X] s :=
  Eq.trans (evalH_splice [] [HGen.Y, HGen.Yi] [] [HGen.Xi, HGen.Y, HGen.Xi, HGen.X] heis_ax_2 s) ((evalH_splice [] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Xi, HGen.X] heis_ax_7 s))

theorem ipr_proof_heis_23 (s : HState) :
    evalHWord [HGen.X, HGen.X, HGen.Xi, HGen.Xi, HGen.X, HGen.Y, HGen.X] s = evalHWord [HGen.X, HGen.X, HGen.Xi, HGen.Xi, HGen.Y, HGen.X, HGen.X, HGen.Z] s :=
  Eq.trans (evalH_splice [HGen.X, HGen.X, HGen.Xi, HGen.Xi] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.X] heis_ax_6 s) ((evalH_splice [HGen.X, HGen.X, HGen.Xi, HGen.Xi, HGen.Y, HGen.X] [HGen.Z, HGen.X] [HGen.X, HGen.Z] [] heis_ax_10 s))

theorem ipr_proof_heis_24 (s : HState) :
    evalHWord [HGen.X, HGen.Xi, HGen.Xi, HGen.Xi, HGen.X, HGen.X] s = evalHWord [] s :=
  Eq.trans (evalH_splice [] [HGen.X, HGen.Xi] [] [HGen.Xi, HGen.Xi, HGen.X, HGen.X] heis_ax_0 s) (Eq.trans (evalH_splice [HGen.Xi] [HGen.Xi, HGen.X] [] [HGen.X] heis_ax_1 s) ((evalH_splice [] [HGen.Xi, HGen.X] [] [] heis_ax_1 s)))

theorem ipr_proof_heis_25 (s : HState) :
    evalHWord [HGen.Yi, HGen.Xi, HGen.X, HGen.Y, HGen.Y, HGen.Yi, HGen.X] s = evalHWord [HGen.Yi, HGen.Xi, HGen.Y, HGen.X, HGen.Z, HGen.Y, HGen.Yi, HGen.X] s :=
  (evalH_splice [HGen.Yi, HGen.Xi] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y, HGen.Yi, HGen.X] heis_ax_6 s)

theorem ipr_proof_heis_26 (s : HState) :
    evalHWord [HGen.Xi, HGen.Y, HGen.X, HGen.X, HGen.Yi, HGen.X] s = evalHWord [HGen.Y, HGen.Xi, HGen.Zi, HGen.Yi, HGen.X, HGen.X, HGen.Zi, HGen.Zi, HGen.X] s :=
  Eq.trans (evalH_splice [] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.X, HGen.X, HGen.Yi, HGen.X] heis_ax_7 s) (Eq.trans (evalH_splice [HGen.Y, HGen.Xi, HGen.Zi, HGen.X] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.X] heis_ax_8 s) (Eq.trans (evalH_splice [HGen.Y, HGen.Xi, HGen.Zi] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.X, HGen.Zi, HGen.X] heis_ax_8 s) ((evalH_splice [HGen.Y, HGen.Xi, HGen.Zi, HGen.Yi, HGen.X] [HGen.Zi, HGen.X] [HGen.X, HGen.Zi] [HGen.Zi, HGen.X] heis_ax_12 s))))

theorem ipr_proof_heis_27 (s : HState) :
    evalHWord [HGen.Yi, HGen.X, HGen.X, HGen.X, HGen.X, HGen.Y, HGen.Y] s = evalHWord [HGen.Yi, HGen.X, HGen.X, HGen.Y, HGen.Z, HGen.X, HGen.Z, HGen.X, HGen.Y] s :=
  Eq.trans (evalH_splice [HGen.Yi, HGen.X, HGen.X, HGen.X] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Y] heis_ax_6 s) (Eq.trans (evalH_splice [HGen.Yi, HGen.X, HGen.X, HGen.X, HGen.Y] [HGen.X, HGen.Z] [HGen.Z, HGen.X] [HGen.Y] (fun t => Eq.symm (heis_ax_10 t)) s) (Eq.trans (evalH_splice [HGen.Yi, HGen.X, HGen.X] [HGen.X, HGen.Y] [HGen.Y, HGen.X, HGen.Z] [HGen.Z, HGen.X, HGen.Y] heis_ax_6 s) ((evalH_splice [HGen.Yi, HGen.X, HGen.X, HGen.Y] [HGen.X, HGen.Z] [HGen.Z, HGen.X] [HGen.Z, HGen.X, HGen.Y] (fun t => Eq.symm (heis_ax_10 t)) s))))

theorem ipr_proof_heis_28 (s : HState) :
    evalHWord [HGen.Xi, HGen.Y, HGen.X, HGen.Xi, HGen.X, HGen.Xi] s = evalHWord [HGen.Y, HGen.Xi, HGen.X, HGen.Zi, HGen.Xi] s :=
  Eq.trans (evalH_splice [HGen.Xi, HGen.Y] [HGen.X, HGen.Xi] [] [HGen.X, HGen.Xi] heis_ax_0 s) (Eq.trans (evalH_splice [] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.X, HGen.Xi] heis_ax_7 s) ((evalH_splice [HGen.Y, HGen.Xi] [HGen.Zi, HGen.X] [HGen.X, HGen.Zi] [HGen.Xi] heis_ax_12 s)))

theorem ipr_proof_heis_29 (s : HState) :
    evalHWord [HGen.X, HGen.Yi, HGen.Yi, HGen.Yi, HGen.Y, HGen.Y, HGen.Yi] s = evalHWord [HGen.Yi, HGen.Zi, HGen.X, HGen.Yi, HGen.Yi, HGen.Y, HGen.Y, HGen.Yi] s :=
  Eq.trans (evalH_splice [] [HGen.X, HGen.Yi] [HGen.Yi, HGen.X, HGen.Zi] [HGen.Yi, HGen.Yi, HGen.Y, HGen.Y, HGen.Yi] heis_ax_8 s) ((evalH_splice [HGen.Yi] [HGen.X, HGen.Zi] [HGen.Zi, HGen.X] [HGen.Yi, HGen.Yi, HGen.Y, HGen.Y, HGen.Yi] (fun t => Eq.symm (heis_ax_12 t)) s))

theorem ipr_proof_heis_30 (s : HState) :
    evalHWord [HGen.Xi, HGen.Y, HGen.Y, HGen.Xi, HGen.Xi, HGen.Y] s = evalHWord [HGen.Y, HGen.Xi, HGen.Zi, HGen.Y, HGen.Xi, HGen.Y, HGen.Xi, HGen.Zi] s :=
  Eq.trans (evalH_splice [HGen.Xi, HGen.Y, HGen.Y, HGen.Xi] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [] heis_ax_7 s) ((evalH_splice [] [HGen.Xi, HGen.Y] [HGen.Y, HGen.Xi, HGen.Zi] [HGen.Y, HGen.Xi, HGen.Y, HGen.Xi, HGen.Zi] heis_ax_7 s))

theorem ipr_proof_heis_31 (s : HState) :
    evalHWord [HGen.Y, HGen.X, HGen.Xi, HGen.Xi, HGen.X, HGen.Xi, HGen.Y] s = evalHWord [HGen.Y, HGen.Xi, HGen.X, HGen.Xi, HGen.Y] s :=
  (evalH_splice [HGen.Y] [HGen.X, HGen.Xi] [] [HGen.Xi, HGen.X, HGen.Xi, HGen.Y] heis_ax_0 s)

theorem ipr_proof_bv64_00 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B0, BGate.B2] s = evalBWord [BGate.B2, BGate.B1, BGate.B4, BGate.B3, BGate.B2, BGate.B0, BGate.B2] s :=
  Eq.trans (evalB_splice [] [BGate.B0, BGate.B1, BGate.B0] [BGate.B2, BGate.B1] [BGate.B3, BGate.B4, BGate.B2, BGate.B0, BGate.B2] bv_ax_14 s) ((evalB_splice [BGate.B2, BGate.B1] [BGate.B3, BGate.B4] [BGate.B4, BGate.B3] [BGate.B2, BGate.B0, BGate.B2] bv_ax_12 s))

theorem ipr_proof_bv64_01 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B5, BGate.B2] s = evalBWord [BGate.B3, BGate.B4, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B5, BGate.B2] s :=
  (evalB_splice [] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B5, BGate.B2] (fun t => Eq.symm (bv_ax_12 t)) s)

theorem ipr_proof_bv64_02 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B5, BGate.B7] s = evalBWord [BGate.B7, BGate.B0, BGate.B7, BGate.B4, BGate.B3, BGate.B2, BGate.B5, BGate.B7] s :=
  Eq.trans (evalB_splice [] [BGate.B0, BGate.B7, BGate.B0] [BGate.B7, BGate.B0, BGate.B7] [BGate.B4, BGate.B2, BGate.B3, BGate.B5, BGate.B7] bv_ax_17 s) ((evalB_splice [BGate.B7, BGate.B0, BGate.B7, BGate.B4] [BGate.B2, BGate.B3] [BGate.B3, BGate.B2] [BGate.B5, BGate.B7] bv_ax_10 s))

theorem ipr_proof_bv64_03 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B4, BGate.B4] s = evalBWord [BGate.B3, BGate.B5, BGate.B2, BGate.B3, BGate.B1, BGate.B4, BGate.B4] s :=
  Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B3] [BGate.B0, BGate.B1, BGate.B0] [BGate.B2, BGate.B1] [BGate.B4, BGate.B4] bv_ax_14 s) ((evalB_splice [BGate.B3, BGate.B5] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] [BGate.B1, BGate.B4, BGate.B4] (fun t => Eq.symm (bv_ax_10 t)) s))

theorem ipr_proof_bv64_04 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B7, BGate.B3] s = evalBWord [BGate.B0, BGate.B3, BGate.B1, BGate.B2, BGate.B4, BGate.B3, BGate.B0, BGate.B7, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B1] [BGate.B0, BGate.B3] [BGate.B3, BGate.B0] [BGate.B4, BGate.B2, BGate.B7, BGate.B3] bv_ax_9 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B3] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [BGate.B2, BGate.B7, BGate.B3] bv_ax_11 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B3, BGate.B4] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B7, BGate.B3] bv_ax_8 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B3] [BGate.B4, BGate.B2] [BGate.B2, BGate.B4, BGate.B3] [BGate.B0, BGate.B7, BGate.B3] bv_ax_16 s) ((evalB_splice [BGate.B0] [BGate.B1, BGate.B3] [BGate.B3, BGate.B1] [BGate.B2, BGate.B4, BGate.B3, BGate.B0, BGate.B7, BGate.B3] bv_ax_13 s)))))

theorem ipr_proof_bv64_05 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B3, BGate.B3] s = evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B2, BGate.B3, BGate.B0, BGate.B3, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B4, BGate.B3, BGate.B5, BGate.B3] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B3, BGate.B3] bv_ax_8 s) ((evalB_splice [BGate.B4, BGate.B3, BGate.B5] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] [BGate.B0, BGate.B3, BGate.B3] (fun t => Eq.symm (bv_ax_10 t)) s))

theorem ipr_proof_bv64_06 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B2, BGate.B3] s = evalBWord [BGate.B0, BGate.B7, BGate.B4, BGate.B0, BGate.B3, BGate.B2, BGate.B2, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B7] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [BGate.B2, BGate.B3, BGate.B2, BGate.B3] bv_ax_11 s) ((evalB_splice [BGate.B0, BGate.B7, BGate.B4, BGate.B0] [BGate.B2, BGate.B3] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] bv_ax_10 s))

theorem ipr_proof_bv64_07 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B0, BGate.B4] s = evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B4, BGate.B0] s :=
  (evalB_splice [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [] bv_ax_11 s)

theorem ipr_proof_bv64_08 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B7, BGate.B1] s = evalBWord [BGate.B0, BGate.B1, BGate.B2, BGate.B0, BGate.B4, BGate.B3, BGate.B3, BGate.B7, BGate.B1] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B0] [BGate.B3, BGate.B4] [BGate.B4, BGate.B3] [BGate.B2, BGate.B7, BGate.B1] bv_ax_12 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B0, BGate.B4] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] [BGate.B7, BGate.B1] (fun t => Eq.symm (bv_ax_10 t)) s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B0] [BGate.B4, BGate.B2] [BGate.B2, BGate.B4, BGate.B3] [BGate.B3, BGate.B7, BGate.B1] bv_ax_16 s) ((evalB_splice [BGate.B0, BGate.B1] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B4, BGate.B3, BGate.B3, BGate.B7, BGate.B1] bv_ax_8 s))))

theorem ipr_proof_bv64_09 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B4, BGate.B7] s = evalBWord [BGate.B3, BGate.B4, BGate.B5, BGate.B3, BGate.B2, BGate.B0, BGate.B4, BGate.B7] s :=
  Eq.trans (evalB_splice [] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B4, BGate.B7] (fun t => Eq.symm (bv_ax_12 t)) s) ((evalB_splice [BGate.B3, BGate.B4, BGate.B5, BGate.B3] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B4, BGate.B7] bv_ax_8 s))

theorem ipr_proof_bv64_10 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B0, BGate.B6] s = evalBWord [BGate.B7, BGate.B0, BGate.B7, BGate.B2, BGate.B3, BGate.B4, BGate.B3, BGate.B0, BGate.B6] s :=
  Eq.trans (evalB_splice [] [BGate.B0, BGate.B7, BGate.B0] [BGate.B7, BGate.B0, BGate.B7] [BGate.B4, BGate.B2, BGate.B3, BGate.B0, BGate.B6] bv_ax_17 s) (Eq.trans (evalB_splice [BGate.B7, BGate.B0, BGate.B7] [BGate.B4, BGate.B2] [BGate.B2, BGate.B4, BGate.B3] [BGate.B3, BGate.B0, BGate.B6] bv_ax_16 s) ((evalB_splice [BGate.B7, BGate.B0, BGate.B7, BGate.B2] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B3, BGate.B0, BGate.B6] (fun t => Eq.symm (bv_ax_12 t)) s)))

theorem ipr_proof_bv64_11 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B7, BGate.B0] s = evalBWord [BGate.B3, BGate.B5, BGate.B0, BGate.B1, BGate.B3, BGate.B0, BGate.B7, BGate.B0] s :=
  Eq.trans (evalB_splice [BGate.B3, BGate.B5] [BGate.B3, BGate.B0] [BGate.B0, BGate.B3] [BGate.B1, BGate.B0, BGate.B7, BGate.B0] (fun t => Eq.symm (bv_ax_9 t)) s) ((evalB_splice [BGate.B3, BGate.B5, BGate.B0] [BGate.B3, BGate.B1] [BGate.B1, BGate.B3] [BGate.B0, BGate.B7, BGate.B0] (fun t => Eq.symm (bv_ax_13 t)) s))

theorem ipr_proof_bv64_12 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B6, BGate.B6] s = evalBWord [BGate.B0, BGate.B3, BGate.B1, BGate.B0, BGate.B4, BGate.B2, BGate.B6, BGate.B6] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B1] [BGate.B0, BGate.B3] [BGate.B3, BGate.B0] [BGate.B4, BGate.B2, BGate.B6, BGate.B6] bv_ax_9 s) ((evalB_splice [BGate.B0] [BGate.B1, BGate.B3] [BGate.B3, BGate.B1] [BGate.B0, BGate.B4, BGate.B2, BGate.B6, BGate.B6] bv_ax_13 s))

theorem ipr_proof_bv64_13 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B7, BGate.B6] s = evalBWord [BGate.B3, BGate.B4, BGate.B5, BGate.B3, BGate.B2, BGate.B0, BGate.B7, BGate.B3, BGate.B5, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B7] [BGate.B6] [BGate.B3, BGate.B5, BGate.B3] [] (fun t => Eq.symm (bv_ax_15 t)) s) (Eq.trans (evalB_splice [] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B7, BGate.B3, BGate.B5, BGate.B3] (fun t => Eq.symm (bv_ax_12 t)) s) ((evalB_splice [BGate.B3, BGate.B4, BGate.B5, BGate.B3] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B7, BGate.B3, BGate.B5, BGate.B3] bv_ax_8 s)))

theorem ipr_proof_bv64_14 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B7, BGate.B1] s = evalBWord [BGate.B0, BGate.B7, BGate.B3, BGate.B0, BGate.B2, BGate.B4, BGate.B3, BGate.B7, BGate.B1] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B0, BGate.B4] [BGate.B2, BGate.B3] [BGate.B3, BGate.B2] [BGate.B7, BGate.B1] bv_ax_10 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B0] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B2, BGate.B7, BGate.B1] (fun t => Eq.symm (bv_ax_12 t)) s) (Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B0, BGate.B3] [BGate.B4, BGate.B2] [BGate.B2, BGate.B4, BGate.B3] [BGate.B7, BGate.B1] bv_ax_16 s) ((evalB_splice [BGate.B0, BGate.B7] [BGate.B0, BGate.B3] [BGate.B3, BGate.B0] [BGate.B2, BGate.B4, BGate.B3, BGate.B7, BGate.B1] bv_ax_9 s))))

theorem ipr_proof_bv64_15 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B7, BGate.B0] s = evalBWord [BGate.B6, BGate.B2, BGate.B1, BGate.B7, BGate.B0] s :=
  Eq.trans (evalB_splice [] [BGate.B3, BGate.B5, BGate.B3] [BGate.B6] [BGate.B0, BGate.B1, BGate.B0, BGate.B7, BGate.B0] bv_ax_15 s) ((evalB_splice [BGate.B6] [BGate.B0, BGate.B1, BGate.B0] [BGate.B2, BGate.B1] [BGate.B7, BGate.B0] bv_ax_14 s))

theorem ipr_proof_bv64_16 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B0, BGate.B3] s = evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B3, BGate.B0] s :=
  (evalB_splice [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2] [BGate.B0, BGate.B3] [BGate.B3, BGate.B0] [] bv_ax_9 s)

theorem ipr_proof_bv64_17 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B4, BGate.B3] s = evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B3, BGate.B2, BGate.B4] s :=
  Eq.trans (evalB_splice [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [] (fun t => Eq.symm (bv_ax_12 t)) s) ((evalB_splice [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0] [BGate.B2, BGate.B3] [BGate.B3, BGate.B2] [BGate.B4] bv_ax_10 s))

theorem ipr_proof_bv64_18 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B3, BGate.B2] s = evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B2, BGate.B3, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2] [BGate.B3, BGate.B3] [] [BGate.B2] bv_ax_3 s) ((evalB_splice [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B2] [] [BGate.B3, BGate.B3] [] (fun t => Eq.symm (bv_ax_3 t)) s))

theorem ipr_proof_bv64_19 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B2, BGate.B2] s = evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B2, BGate.B1, BGate.B2, BGate.B2] s :=
  (evalB_splice [BGate.B3, BGate.B5, BGate.B3] [BGate.B0, BGate.B1, BGate.B0] [BGate.B2, BGate.B1] [BGate.B2, BGate.B2] bv_ax_14 s)

theorem ipr_proof_bv64_20 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B4, BGate.B0] s = evalBWord [BGate.B0, BGate.B1, BGate.B4, BGate.B0, BGate.B2, BGate.B3, BGate.B0, BGate.B4] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2] [BGate.B4, BGate.B0] [BGate.B0, BGate.B4] [] (fun t => Eq.symm (bv_ax_11 t)) s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B0] [BGate.B3, BGate.B4] [BGate.B4, BGate.B3] [BGate.B2, BGate.B0, BGate.B4] bv_ax_12 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [BGate.B3, BGate.B2, BGate.B0, BGate.B4] bv_ax_11 s) ((evalB_splice [BGate.B0, BGate.B1, BGate.B4, BGate.B0] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] [BGate.B0, BGate.B4] (fun t => Eq.symm (bv_ax_10 t)) s))))

theorem ipr_proof_bv64_21 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B2, BGate.B4] s = evalBWord [BGate.B3, BGate.B4, BGate.B5, BGate.B0, BGate.B3, BGate.B2, BGate.B2, BGate.B4] s :=
  Eq.trans (evalB_splice [] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B2, BGate.B4] (fun t => Eq.symm (bv_ax_12 t)) s) ((evalB_splice [BGate.B3, BGate.B4, BGate.B5] [BGate.B3, BGate.B0] [BGate.B0, BGate.B3] [BGate.B2, BGate.B2, BGate.B4] (fun t => Eq.symm (bv_ax_9 t)) s))

theorem ipr_proof_bv64_22 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B3, BGate.B4] s = evalBWord [BGate.B7, BGate.B0, BGate.B7, BGate.B3, BGate.B2, BGate.B4, BGate.B3, BGate.B4, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3] [BGate.B3, BGate.B4] [BGate.B4, BGate.B3] [] bv_ax_12 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B0] [BGate.B4, BGate.B2] [BGate.B2, BGate.B4, BGate.B3] [BGate.B3, BGate.B4, BGate.B3] bv_ax_16 s) (Eq.trans (evalB_splice [] [BGate.B0, BGate.B7, BGate.B0] [BGate.B7, BGate.B0, BGate.B7] [BGate.B2, BGate.B4, BGate.B3, BGate.B3, BGate.B4, BGate.B3] bv_ax_17 s) (Eq.trans (evalB_splice [BGate.B7, BGate.B0, BGate.B7, BGate.B2] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B3, BGate.B4, BGate.B3] (fun t => Eq.symm (bv_ax_12 t)) s) ((evalB_splice [BGate.B7, BGate.B0, BGate.B7] [BGate.B2, BGate.B3] [BGate.B3, BGate.B2] [BGate.B4, BGate.B3, BGate.B4, BGate.B3] bv_ax_10 s)))))

theorem ipr_proof_bv64_23 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B2, BGate.B4] s = evalBWord [BGate.B3, BGate.B5, BGate.B2, BGate.B1, BGate.B3, BGate.B2, BGate.B4] s :=
  Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B3] [BGate.B0, BGate.B1, BGate.B0] [BGate.B2, BGate.B1] [BGate.B2, BGate.B4] bv_ax_14 s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] [BGate.B1, BGate.B2, BGate.B4] (fun t => Eq.symm (bv_ax_10 t)) s) ((evalB_splice [BGate.B3, BGate.B5, BGate.B2] [BGate.B3, BGate.B1] [BGate.B1, BGate.B3] [BGate.B2, BGate.B4] (fun t => Eq.symm (bv_ax_13 t)) s)))

theorem ipr_proof_bv64_24 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B7, BGate.B2] s = evalBWord [BGate.B0, BGate.B1, BGate.B4, BGate.B3, BGate.B2, BGate.B0, BGate.B7, BGate.B2] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B1] [BGate.B0, BGate.B3] [BGate.B3, BGate.B0] [BGate.B4, BGate.B2, BGate.B7, BGate.B2] bv_ax_9 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B3] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [BGate.B2, BGate.B7, BGate.B2] bv_ax_11 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1] [BGate.B3, BGate.B4] [BGate.B4, BGate.B3] [BGate.B0, BGate.B2, BGate.B7, BGate.B2] bv_ax_12 s) ((evalB_splice [BGate.B0, BGate.B1, BGate.B4, BGate.B3] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B7, BGate.B2] bv_ax_8 s))))

theorem ipr_proof_bv64_25 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B7, BGate.B6] s = evalBWord [BGate.B4, BGate.B6, BGate.B0, BGate.B2, BGate.B7, BGate.B6] s :=
  (evalB_splice [BGate.B4] [BGate.B3, BGate.B5, BGate.B3] [BGate.B6] [BGate.B0, BGate.B2, BGate.B7, BGate.B6] bv_ax_15 s)

theorem ipr_proof_bv64_26 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B2, BGate.B5] s = evalBWord [BGate.B0, BGate.B7, BGate.B2, BGate.B4, BGate.B3, BGate.B0, BGate.B3, BGate.B2, BGate.B5] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B7] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [BGate.B2, BGate.B3, BGate.B2, BGate.B5] bv_ax_11 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B7, BGate.B4] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B3, BGate.B2, BGate.B5] bv_ax_8 s) ((evalB_splice [BGate.B0, BGate.B7] [BGate.B4, BGate.B2] [BGate.B2, BGate.B4, BGate.B3] [BGate.B0, BGate.B3, BGate.B2, BGate.B5] bv_ax_16 s)))

theorem ipr_proof_bv64_27 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B5, BGate.B3] s = evalBWord [BGate.B3, BGate.B5, BGate.B2, BGate.B1, BGate.B6] s :=
  Eq.trans (evalB_splice [BGate.B3, BGate.B5] [BGate.B3, BGate.B0] [BGate.B0, BGate.B3] [BGate.B1, BGate.B0, BGate.B5, BGate.B3] (fun t => Eq.symm (bv_ax_9 t)) s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B0] [BGate.B3, BGate.B1] [BGate.B1, BGate.B3] [BGate.B0, BGate.B5, BGate.B3] (fun t => Eq.symm (bv_ax_13 t)) s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B0, BGate.B1] [BGate.B3, BGate.B0] [BGate.B0, BGate.B3] [BGate.B5, BGate.B3] (fun t => Eq.symm (bv_ax_9 t)) s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B0, BGate.B1, BGate.B0] [BGate.B3, BGate.B5, BGate.B3] [BGate.B6] [] bv_ax_15 s) ((evalB_splice [BGate.B3, BGate.B5] [BGate.B0, BGate.B1, BGate.B0] [BGate.B2, BGate.B1] [BGate.B6] bv_ax_14 s)))))

theorem ipr_proof_bv64_28 (s : BState) :
    evalBWord [BGate.B0, BGate.B1, BGate.B0, BGate.B3, BGate.B4, BGate.B2, BGate.B2, BGate.B5] s = evalBWord [BGate.B0, BGate.B1, BGate.B4, BGate.B0, BGate.B2, BGate.B3, BGate.B2, BGate.B5] s :=
  Eq.trans (evalB_splice [BGate.B0, BGate.B1, BGate.B0] [BGate.B3, BGate.B4] [BGate.B4, BGate.B3] [BGate.B2, BGate.B2, BGate.B5] bv_ax_12 s) (Eq.trans (evalB_splice [BGate.B0, BGate.B1] [BGate.B0, BGate.B4] [BGate.B4, BGate.B0] [BGate.B3, BGate.B2, BGate.B2, BGate.B5] bv_ax_11 s) ((evalB_splice [BGate.B0, BGate.B1, BGate.B4, BGate.B0] [BGate.B3, BGate.B2] [BGate.B2, BGate.B3] [BGate.B2, BGate.B5] (fun t => Eq.symm (bv_ax_10 t)) s)))

theorem ipr_proof_bv64_29 (s : BState) :
    evalBWord [BGate.B4, BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B0, BGate.B7] s = evalBWord [BGate.B3, BGate.B4, BGate.B5, BGate.B3, BGate.B2, BGate.B0, BGate.B0, BGate.B7] s :=
  Eq.trans (evalB_splice [] [BGate.B4, BGate.B3] [BGate.B3, BGate.B4] [BGate.B5, BGate.B3, BGate.B0, BGate.B2, BGate.B0, BGate.B7] (fun t => Eq.symm (bv_ax_12 t)) s) ((evalB_splice [BGate.B3, BGate.B4, BGate.B5, BGate.B3] [BGate.B0, BGate.B2] [BGate.B2, BGate.B0] [BGate.B0, BGate.B7] bv_ax_8 s))

theorem ipr_proof_bv64_30 (s : BState) :
    evalBWord [BGate.B0, BGate.B7, BGate.B0, BGate.B4, BGate.B2, BGate.B3, BGate.B1, BGate.B2] s = evalBWord [BGate.B7, BGate.B0, BGate.B7, BGate.B4, BGate.B3, BGate.B2, BGate.B1, BGate.B2] s :=
  Eq.trans (evalB_splice [] [BGate.B0, BGate.B7, BGate.B0] [BGate.B7, BGate.B0, BGate.B7] [BGate.B4, BGate.B2, BGate.B3, BGate.B1, BGate.B2] bv_ax_17 s) ((evalB_splice [BGate.B7, BGate.B0, BGate.B7, BGate.B4] [BGate.B2, BGate.B3] [BGate.B3, BGate.B2] [BGate.B1, BGate.B2] bv_ax_10 s))

theorem ipr_proof_bv64_31 (s : BState) :
    evalBWord [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0, BGate.B1, BGate.B1] s = evalBWord [BGate.B3, BGate.B5, BGate.B0, BGate.B1, BGate.B0, BGate.B1, BGate.B1, BGate.B3] s :=
  Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B3, BGate.B0, BGate.B1, BGate.B0] [BGate.B1, BGate.B1] [] [] bv_ax_1 s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5] [BGate.B3, BGate.B0] [BGate.B0, BGate.B3] [BGate.B1, BGate.B0] (fun t => Eq.symm (bv_ax_9 t)) s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B0] [BGate.B3, BGate.B1] [BGate.B1, BGate.B3] [BGate.B0] (fun t => Eq.symm (bv_ax_13 t)) s) (Eq.trans (evalB_splice [BGate.B3, BGate.B5, BGate.B0, BGate.B1] [BGate.B3, BGate.B0] [BGate.B0, BGate.B3] [] (fun t => Eq.symm (bv_ax_9 t)) s) ((evalB_splice [BGate.B3, BGate.B5, BGate.B0, BGate.B1, BGate.B0] [] [BGate.B1, BGate.B1] [BGate.B3] (fun t => Eq.symm (bv_ax_1 t)) s)))))

#print axioms ipr_proof_heis_00
#print axioms ipr_proof_heis_01
#print axioms ipr_proof_heis_02
#print axioms ipr_proof_heis_03
#print axioms ipr_proof_heis_04
#print axioms ipr_proof_heis_05
#print axioms ipr_proof_heis_06
#print axioms ipr_proof_heis_07
#print axioms ipr_proof_heis_08
#print axioms ipr_proof_heis_09
#print axioms ipr_proof_heis_10
#print axioms ipr_proof_heis_11
#print axioms ipr_proof_heis_12
#print axioms ipr_proof_heis_13
#print axioms ipr_proof_heis_14
#print axioms ipr_proof_heis_15
#print axioms ipr_proof_heis_16
#print axioms ipr_proof_heis_17
#print axioms ipr_proof_heis_18
#print axioms ipr_proof_heis_19
#print axioms ipr_proof_heis_20
#print axioms ipr_proof_heis_21
#print axioms ipr_proof_heis_22
#print axioms ipr_proof_heis_23
#print axioms ipr_proof_heis_24
#print axioms ipr_proof_heis_25
#print axioms ipr_proof_heis_26
#print axioms ipr_proof_heis_27
#print axioms ipr_proof_heis_28
#print axioms ipr_proof_heis_29
#print axioms ipr_proof_heis_30
#print axioms ipr_proof_heis_31
#print axioms ipr_proof_bv64_00
#print axioms ipr_proof_bv64_01
#print axioms ipr_proof_bv64_02
#print axioms ipr_proof_bv64_03
#print axioms ipr_proof_bv64_04
#print axioms ipr_proof_bv64_05
#print axioms ipr_proof_bv64_06
#print axioms ipr_proof_bv64_07
#print axioms ipr_proof_bv64_08
#print axioms ipr_proof_bv64_09
#print axioms ipr_proof_bv64_10
#print axioms ipr_proof_bv64_11
#print axioms ipr_proof_bv64_12
#print axioms ipr_proof_bv64_13
#print axioms ipr_proof_bv64_14
#print axioms ipr_proof_bv64_15
#print axioms ipr_proof_bv64_16
#print axioms ipr_proof_bv64_17
#print axioms ipr_proof_bv64_18
#print axioms ipr_proof_bv64_19
#print axioms ipr_proof_bv64_20
#print axioms ipr_proof_bv64_21
#print axioms ipr_proof_bv64_22
#print axioms ipr_proof_bv64_23
#print axioms ipr_proof_bv64_24
#print axioms ipr_proof_bv64_25
#print axioms ipr_proof_bv64_26
#print axioms ipr_proof_bv64_27
#print axioms ipr_proof_bv64_28
#print axioms ipr_proof_bv64_29
#print axioms ipr_proof_bv64_30
#print axioms ipr_proof_bv64_31

end IprProofSynthesized
