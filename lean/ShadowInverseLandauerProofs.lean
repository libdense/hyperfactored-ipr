/-
  ShadowInverseLandauerProofs.lean — Pure-Kernel Lean 4.37.1 Formal Spine (Pillar Q1)
  Exact Landauer Witness Lifting for Non-Invertible Systems ("Shadow-Inverse IPR")

  Zero Mathlib, zero sorryAx, zero native_decide, zero Lean.ofReduceBool, zero custom axioms.
  Proves:
    1. landauer_witness_lift_bijection:
       Any lossy map F paired with a fiber-separating witness W and decoder D
       yields an injective lifted map F~(x) = (F x, W x) with exact left inverse.
    2. landauer_witness_chain_exact:
       Inductive multi-step chain of T lifted irreversible operators unwinds bit-for-bit to x0.
    3. landauer_fiber_cardinality_bound:
       Discrete Landauer pigeonhole lower bound: M <= N * K whenever an M-state domain
       is lifted injectively into (Fin N x Fin K).
    4. lift_shr32_exact:
       Universal BitVec 32 logical right shift (x >>> k) + dropped low k-bit witness.
    5. lift_and_mask32_exact:
       Universal BitVec 32 bitmask (x &&& m) + masked-off witness (x &&& ~~~m).
    6. lift_sat_add_u32_exact:
       Universal saturating 32-bit unsigned add + overflow-excess witness.
    7. lift_branch_mux32_exact:
       Universal lossy branch merge + 1-bit selector/discarded-branch witness.
-/

namespace ShadowInverseIPR

/- ============================================================================
   1. General Landauer Witness Lifting Bijectivity & Multi-Step Chain Unwind
   ============================================================================ -/

def liftMap {α β ω : Type} (F : α → β) (W : α → ω) (x : α) : β × ω :=
  (F x, W x)

theorem landauer_witness_lift_bijection
    {α β ω : Type} (F : α → β) (W : α → ω) (D : β → ω → α)
    (h_inv : ∀ x : α, D (F x) (W x) = x) :
    (∀ x : α, D (liftMap F W x).1 (liftMap F W x).2 = x) ∧
    (∀ x₁ x₂ : α, liftMap F W x₁ = liftMap F W x₂ → x₁ = x₂) := by
  constructor
  · intro x
    exact h_inv x
  · intro x₁ x₂ heq
    have h1 : D (liftMap F W x₁).1 (liftMap F W x₁).2 =
              D (liftMap F W x₂).1 (liftMap F W x₂).2 := by
      rw [heq]
    simpa [liftMap, h_inv] using h1

/-- Multi-step forward execution accumulating a reversed witness stack. -/
def chainFwd {α ω : Type} (F : α → α) (W : α → ω) : Nat → α → α × List ω
  | 0, x => (x, [])
  | t + 1, x =>
      let (y, ws) := chainFwd F W t (F x)
      (y, W x :: ws)

/-- Multi-step backward unwind consuming the witness stack in reverse order. -/
def chainBwd {α ω : Type} (D : α → ω → α) : α → List ω → α
  | y, [] => y
  | y, w :: ws => D (chainBwd D y ws) w

theorem landauer_witness_chain_exact
    {α ω : Type} (F : α → α) (W : α → ω) (D : α → ω → α)
    (h_inv : ∀ x : α, D (F x) (W x) = x) :
    ∀ (t : Nat) (x : α),
      let res := chainFwd F W t x
      chainBwd D res.1 res.2 = x := by
  intro t
  induction t with
  | zero =>
      intro x
      rfl
  | succ k ih =>
      intro x
      simp only [chainFwd, chainBwd]
      rw [ih (F x)]
      exact h_inv x

/- ============================================================================
   2. Discrete Landauer Fiber-Cardinality Lower Bound (M <= N * K)
   ============================================================================ -/

/-- Helper: injectivity of f : Fin m -> Fin n implies m <= n (proved from scratch, zero Mathlib). -/
def skipVal (a x : Nat) : Nat :=
  if x < a then x else x - 1

theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ i j : Fin m, f i = f j → i = j) → m ≤ n := by
  intro m
  induction m with
  | zero =>
      intro n _ _
      exact Nat.zero_le n
  | succ m' ih =>
      intro n f hinj
      cases n with
      | zero =>
          exact False.elim (Nat.not_lt_zero (f ⟨0, Nat.zero_lt_succ m'⟩).val
            (f ⟨0, Nat.zero_lt_succ m'⟩).isLt)
      | succ n' =>
          let a := (f ⟨m', Nat.lt_succ_self m'⟩).val
          have ha_lt : a < n' + 1 := (f ⟨m', Nat.lt_succ_self m'⟩).isLt
          let g : Fin m' → Fin n' := fun i =>
            let fi := f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩
            have hne : fi.val ≠ a := by
              intro heq
              have hf : f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩ =
                        f ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext heq
              have hi := hinj _ _ hf
              have hval : i.val = m' := congrArg Fin.val hi
              exact Nat.ne_of_lt i.isLt hval
            ⟨skipVal a fi.val, by
              unfold skipVal
              split <;> omega⟩
          have hg_inj : ∀ i j : Fin m', g i = g j → i = j := by
            intro i j hge
            have hval : (g i).val = (g j).val := congrArg Fin.val hge
            dsimp [g, skipVal] at hval
            have hne_i : (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩).val ≠ a := by
              intro heq
              have hf : f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩ =
                        f ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext heq
              have hi := hinj _ _ hf
              exact Nat.ne_of_lt i.isLt (congrArg Fin.val hi)
            have hne_j : (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m')⟩).val ≠ a := by
              intro heq
              have hf : f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m')⟩ =
                        f ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext heq
              have hj := hinj _ _ hf
              exact Nat.ne_of_lt j.isLt (congrArg Fin.val hj)
            have hfeq : (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩).val =
                        (f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m')⟩).val := by
              split at hval <;> split at hval <;> omega
            have hfin : f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m')⟩ =
                        f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m')⟩ := Fin.ext hfeq
            have hij := hinj _ _ hfin
            exact Fin.ext (congrArg (fun z : Fin (m' + 1) => z.val) hij)
          have hle := ih g hg_inj
          omega

theorem landauer_fiber_cardinality_bound
    {M N K : Nat}
    (F : Fin M → Fin N) (W : Fin M → Fin K) (D : Fin N → Fin K → Fin M)
    (h_inv : ∀ x : Fin M, D (F x) (W x) = x) :
    M ≤ N * K := by
  let enc : Fin M → Fin (N * K) := fun x =>
    ⟨(F x).val * K + (W x).val, by
      have hF : (F x).val < N := (F x).isLt
      have hW : (W x).val < K := (W x).isLt
      have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) hW
      have h1 : (F x).val + 1 ≤ N := hF
      have h2 : ((F x).val + 1) * K ≤ N * K := Nat.mul_le_mul_right K h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega⟩
  have henc_inj : ∀ x₁ x₂ : Fin M, enc x₁ = enc x₂ → x₁ = x₂ := by
    intro x₁ x₂ heq
    have hval : (F x₁).val * K + (W x₁).val = (F x₂).val * K + (W x₂).val :=
      congrArg Fin.val heq
    have hW1 : (W x₁).val < K := (W x₁).isLt
    have hW2 : (W x₂).val < K := (W x₂).isLt
    have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) hW1
    have hq1 : ((F x₁).val * K + (W x₁).val) / K = (F x₁).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hW1, Nat.add_zero]
    have hq2 : ((F x₂).val * K + (W x₂).val) / K = (F x₂).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hW2, Nat.add_zero]
    have hF_eq : F x₁ = F x₂ := by
      apply Fin.ext
      rw [← hq1, ← hq2, hval]
    have hr1 : ((F x₁).val * K + (W x₁).val) % K = (W x₁).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hW1]
    have hr2 : ((F x₂).val * K + (W x₂).val) % K = (W x₂).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hW2]
    have hW_eq : W x₁ = W x₂ := by
      apply Fin.ext
      rw [← hr1, ← hr2, hval]
    have hD : D (F x₁) (W x₁) = D (F x₂) (W x₂) := by rw [hF_eq, hW_eq]
    simpa [h_inv] using hD
  exact fin_inj_le enc henc_inj

/- ============================================================================
   3. Four Universal BitVec 32 Irreversible Operator Landauer Lifts
   ============================================================================ -/

/-- Lift 1: Logical right shift (x >>> k) + dropped low k-bit witness (x &&& (2^k - 1)). -/
def shrFwd (k : Nat) (x : BitVec 32) : BitVec 32 := x >>> k
def shrWit (k : Nat) (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (x.toNat % 2 ^ k)
def shrDec (k : Nat) (y w : BitVec 32) : BitVec 32 :=
  (y <<< k) ||| w

theorem lift_shr32_exact (x : BitVec 32) (k : Nat) (hk : k < 32) :
    shrDec k (shrFwd k x) (shrWit k x) = x := by
  unfold shrDec shrFwd shrWit
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  have hpow_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have hmod_lt : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt x.toNat hpow_pos
  have hmod_lt32 : x.toNat % 2 ^ k < 2 ^ 32 := Nat.lt_trans hmod_lt hpow_lt
  have hdiv_mul : (x.toNat / 2 ^ k) * 2 ^ k + x.toNat % 2 ^ k = x.toNat := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x.toNat (2 ^ k)
  have hshift_eq : ((x >>> k) <<< k).toNat = (x.toNat / 2 ^ k) * 2 ^ k := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hx : x.toNat < 2 ^ 32 := x.isLt
    have hlt : (x.toNat / 2 ^ k) * 2 ^ k < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt hlt
  have hw_eq : (BitVec.ofNat 32 (x.toNat % 2 ^ k)).toNat = x.toNat % 2 ^ k := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt32]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  by_cases hik : i < k
  · have hfalse : ¬ (k ≤ i) := by omega
    simp only [hik, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    show (BitVec.ofNat 32 (x.toNat % 2 ^ k)).toNat.testBit i = x.toNat.testBit i
    rw [hw_eq, Nat.testBit_mod_two_pow]
    simp [hik]
  · have hge : k ≤ i := by omega
    have hw_zero : (BitVec.ofNat 32 (x.toNat % 2 ^ k))[i] = false := by
      show (BitVec.ofNat 32 (x.toNat % 2 ^ k)).toNat.testBit i = false
      rw [hw_eq, Nat.testBit_mod_two_pow]
      simp [hik]
    have hik_f : decide (i < k) = false := decide_eq_false hik
    have hsub_add : i - k + k = i := Nat.sub_add_cancel hge
    have hsub_lt : i - k < 32 := by omega
    simp only [hik_f, Bool.not_false, Bool.true_and, hw_zero, Bool.or_false]
    have heq_idx : k + (i - k) = i := by omega
    rw [heq_idx]
    exact BitVec.getLsbD_eq_getElem hi

/-- Lift 2: Bitmask AND (x &&& m) + masked-off witness (x &&& ~~~m). -/
def andFwd (m x : BitVec 32) : BitVec 32 := x &&& m
def andWit (m x : BitVec 32) : BitVec 32 := x &&& (~~~m)
def andDec (y w : BitVec 32) : BitVec 32 := y ||| w

theorem lift_and_mask32_exact (m x : BitVec 32) :
    andDec (andFwd m x) (andWit m x) = x := by
  unfold andDec andFwd andWit
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases m[i] <;> decide

/-- Lift 3: Saturating 32-bit unsigned add min(x + c, 2^32 - 1) + overflow-excess witness. -/
def u32Max : Nat := 2 ^ 32 - 1

def satAddFwd (c : BitVec 32) (x : BitVec 32) : BitVec 32 :=
  if x.toNat + c.toNat ≤ u32Max then x + c else BitVec.ofNat 32 u32Max

def satAddWit (c : BitVec 32) (x : BitVec 32) : BitVec 32 :=
  if x.toNat + c.toNat ≤ u32Max then 0#32
  else BitVec.ofNat 32 (x.toNat + c.toNat - u32Max)

def satAddDec (c : BitVec 32) (y w : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (y.toNat + w.toNat - c.toNat)

theorem lift_sat_add_u32_exact (c x : BitVec 32) :
    satAddDec c (satAddFwd c x) (satAddWit c x) = x := by
  unfold satAddDec satAddFwd satAddWit u32Max
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hc : c.toNat < 2 ^ 32 := c.isLt
  apply BitVec.eq_of_toNat_eq
  by_cases h : x.toNat + c.toNat ≤ 2 ^ 32 - 1
  · simp only [h, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : x.toNat + c.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : x.toNat + c.toNat + 0 % 2 ^ 32 - c.toNat = x.toNat := by omega
    rw [hsub, Nat.mod_eq_of_lt hx]
  · simp only [h, ↓reduceIte, BitVec.toNat_ofNat]
    have hmax_lt : 2 ^ 32 - 1 < 2 ^ 32 := by decide
    have hex_lt : x.toNat + c.toNat - (2 ^ 32 - 1) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hmax_lt, Nat.mod_eq_of_lt hex_lt]
    have hrec : 2 ^ 32 - 1 + (x.toNat + c.toNat - (2 ^ 32 - 1)) - c.toNat = x.toNat := by omega
    rw [hrec, Nat.mod_eq_of_lt hx]

/-- Lift 4: Lossy conditional branch merge (mux) + 1-bit selector & discarded operand witness. -/
def muxFwd (cond : Bool) (a b : BitVec 32) : BitVec 32 :=
  if cond then a else b

def muxWit (cond : Bool) (a b : BitVec 32) : Bool × BitVec 32 :=
  (cond, if cond then b else a)

def muxDec (y : BitVec 32) (w : Bool × BitVec 32) : BitVec 32 × BitVec 32 :=
  if w.1 then (y, w.2) else (w.2, y)

theorem lift_branch_mux32_exact (cond : Bool) (a b : BitVec 32) :
    muxDec (muxFwd cond a b) (muxWit cond a b) = (a, b) := by
  cases cond <;> rfl

end ShadowInverseIPR

#print axioms ShadowInverseIPR.landauer_witness_lift_bijection
#print axioms ShadowInverseIPR.landauer_witness_chain_exact
#print axioms ShadowInverseIPR.landauer_fiber_cardinality_bound
#print axioms ShadowInverseIPR.lift_shr32_exact
#print axioms ShadowInverseIPR.lift_and_mask32_exact
#print axioms ShadowInverseIPR.lift_sat_add_u32_exact
#print axioms ShadowInverseIPR.lift_branch_mux32_exact
