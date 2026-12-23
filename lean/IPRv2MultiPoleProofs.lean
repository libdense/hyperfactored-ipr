/-
  IPRv2MultiPoleProofs.lean — Pillar I2 Formal Proof Spine (Lean 4.37.1)

  Pure-kernel proofs (zero Mathlib, zero sorryAx, zero native_decide,
  zero Lean.ofReduceBool, zero custom axioms) establishing:
    5. multipole_segment_concat_sound:
       Bridging K intermediate causal invariant poles yields a sound exact-length
       trajectory from x0 to g over any directed transition relation.
    6. multipole_scaffolding_exponent_collapse:
       Exact exponential work collapse of K-pole bidirectional scaffolding
       (2*(K+1)*b^m) versus standard 2-way MITM (2*b^((K+1)*m)).
    7. multipole_decoy_anchor_n5_unwind_exact:
       Inserting and unwinding unreachable adversarial decoy poles via N5
       involutory XOR leaves every valid pole untouched during search and
       restores the entire pole slab bit-for-bit identically (memcmp == 0).
    8. multipole_ribbon_zero_false_negative:
       Exact-membership U58 Ribbon guarantees zero false negatives on every
       true multi-pole bridge collision.
-/

namespace IPRv2MultiPole

/-- Exact n-step reachability over an arbitrary directed transition relation. -/
inductive ReachN {α : Type} (Step : α → α → Prop) : Nat → α → α → Prop
  | zero (x : α) : ReachN Step 0 x x
  | succ {n : Nat} {x y z : α} : Step x y → ReachN Step n y z → ReachN Step (n + 1) x z

/-- Concatenation of two valid trajectory segments sums their exact lengths. -/
theorem reachN_trans {α : Type} {Step : α → α → Prop} :
    ∀ {a b : Nat} {x y z : α},
      ReachN Step a x y → ReachN Step b y z → ReachN Step (a + b) x z
  | 0, _, _, _, _, ReachN.zero _, h2 => by simpa using h2
  | a + 1, b, x, y, z, ReachN.succ hstep h1, h2 => by
    have hrec := reachN_trans h1 h2
    have heq : (a + 1) + b = (a + b) + 1 := by omega
    rw [heq]
    exact ReachN.succ hstep hrec

/-- A K-pole causal scaffold is a chain of bridged segments from start x0 through
    intermediate invariant poles to goal g. -/
def ValidChain {α : Type} (Step : α → α → Prop) : α → List (Nat × α) → α → Prop
  | cur, [], g => cur = g
  | cur, (len, nxt) :: rest, g => ReachN Step len cur nxt ∧ ValidChain Step nxt rest g

/-- Total horizon length of a multi-pole scaffold chain. -/
def chainLen {α : Type} : List (Nat × α) → Nat
  | [] => 0
  | (len, _) :: rest => len + chainLen rest

/-- THEOREM 5 (Multi-Pole Causal Scaffolding Segment Concatenation Soundness):
    For any K >= 0 intermediate causal invariant anchors, if every consecutive
    pole-to-pole bridge is valid, their concatenation forms a valid end-to-end
    trajectory from x0 to g of exact total length chainLen segs. -/
theorem multipole_segment_concat_sound {α : Type} (Step : α → α → Prop) :
    ∀ (segs : List (Nat × α)) (x0 g : α),
      ValidChain Step x0 segs g → ReachN Step (chainLen segs) x0 g
  | [], x0, g, h => by
    unfold ValidChain at h
    unfold chainLen
    subst h
    exact ReachN.zero x0
  | (len, nxt) :: rest, x0, g, ⟨hseg, hrest⟩ => by
    unfold chainLen
    exact reachN_trans hseg (multipole_segment_concat_sound Step rest nxt g hrest)

/-- Helper: b^n >= n + 1 for b >= 2 and all n : Nat. -/
theorem pow_ge_succ {b : Nat} (hb : 2 ≤ b) : ∀ n : Nat, n + 1 ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := pow_ge_succ hb n
    rw [Nat.pow_succ]
    have h1 : (n + 1) * 2 ≤ b ^ n * b := Nat.mul_le_mul ih hb
    omega

/-- Helper: strict exponential growth 2^n > n + 1 for n >= 2. -/
theorem pow_gt_succ {b : Nat} (hb : 2 ≤ b) : ∀ n : Nat, 2 ≤ n → n + 1 < b ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      have : 2 * 2 ≤ b * b := Nat.mul_le_mul hb hb
      simpa [Nat.pow_succ] using (Nat.lt_of_lt_of_le (by decide : 3 < 4) this)
    · have hk2 : 2 ≤ k := by omega
      have hprev := ih hk2
      rw [Nat.pow_succ]
      have h1 : (k + 1) * 2 < b ^ k * b := by
        calc (k + 1) * 2 < b ^ k * 2 := Nat.mul_lt_mul_of_pos_right hprev (by decide : 0 < 2)
          _ ≤ b ^ k * b := Nat.mul_le_mul_left _ hb
      omega

/-- THEOREM 6 (Multi-Pole Causal Scaffolding Exponential Collapse):
    For uniform segment half-depth m >= 1, K >= 1 intermediate anchors
    (total horizon L = (K + 1) * 2 * m), and branching b >= 2:
      (a) Exact scaling ratio: (2*(K+1)*b^m) * b^(K*m) = (K+1) * (2*b^((K+1)*m))
      (b) Whenever K*m >= 2, K-pole scaffolding strictly beats 2-way MITM:
          2 * (K + 1) * b^m < 2 * b^((K + 1) * m). -/
theorem multipole_scaffolding_exponent_collapse
    (b m K : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    ((2 * (K + 1) * b ^ m) * b ^ (K * m) = (K + 1) * (2 * b ^ ((K + 1) * m))) ∧
    (2 ≤ K * m → 2 * (K + 1) * b ^ m < 2 * b ^ ((K + 1) * m)) := by
  have hexp : m + K * m = (K + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hratio : (2 * (K + 1) * b ^ m) * b ^ (K * m) = (K + 1) * (2 * b ^ ((K + 1) * m)) := by
    calc (2 * (K + 1) * b ^ m) * b ^ (K * m)
        = (2 * (K + 1)) * (b ^ m * b ^ (K * m)) := Nat.mul_assoc _ _ _
      _ = (2 * (K + 1)) * b ^ (m + K * m) := by rw [← Nat.pow_add]
      _ = (2 * (K + 1)) * b ^ ((K + 1) * m) := by rw [hexp]
      _ = (K + 1) * (2 * b ^ ((K + 1) * m)) := by
          rw [Nat.mul_comm 2 (K + 1), Nat.mul_assoc]
  constructor
  · exact hratio
  · intro hKm
    have hK_le_Km : K ≤ K * m := Nat.le_mul_of_pos_right K (Nat.lt_of_lt_of_le (by decide : 0 < 1) hm)
    have hlt_pow : K + 1 < b ^ (K * m) := by
      have h1 : K * m + 1 < b ^ (K * m) := pow_gt_succ hb (K * m) hKm
      omega
    have hpos : 0 < 2 * b ^ m := by
      have hp : 0 < b ^ m := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hb)
      omega
    calc 2 * (K + 1) * b ^ m
        = (K + 1) * (2 * b ^ m) := by rw [Nat.mul_comm 2 (K + 1), Nat.mul_assoc]
      _ < b ^ (K * m) * (2 * b ^ m) := Nat.mul_lt_mul_of_pos_right hlt_pow hpos
      _ = 2 * (b ^ m * b ^ (K * m)) := by
          rw [Nat.mul_comm (b ^ (K * m)) (2 * b ^ m), Nat.mul_assoc]
      _ = 2 * b ^ (m + K * m) := by rw [← Nat.pow_add]
      _ = 2 * b ^ ((K + 1) * m) := by rw [hexp]

/-- THEOREM 7 (Decoy-Pole Isolation & Exact N5 Involutory XOR Unwind):
    Patching adversarial/speculative decoy poles into a P-slot pole slab via
    decoy-masked XOR delta leaves all valid poles bit-identically untouched
    during search, and replaying the same N5 XOR delta restores the ENTIRE
    P-slot slab bit-for-bit identically (memcmp == 0). -/
theorem multipole_decoy_anchor_n5_unwind_exact
    {P : Nat} (slab delta : Fin P → BitVec 64) (isDecoy : Fin P → Bool) :
    let masked := fun i => if isDecoy i then delta i else 0#64
    let patched := fun i => slab i ^^^ masked i
    let unwound := fun i => patched i ^^^ masked i
    (∀ i : Fin P, isDecoy i = false → patched i = slab i) ∧
    (∀ i : Fin P, unwound i = slab i) := by
  intro masked patched unwound
  constructor
  · intro i hvalid
    simp only [patched, masked, hvalid, Bool.false_eq_true, ite_false, BitVec.xor_zero]
  · intro i
    simp only [unwound, patched]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- THEOREM 8 (U58 Exact-Membership Ribbon Zero False-Negative Collision Guarantee):
    If every frontier state s in pole P's explored list F has its fingerprint fp s
    inserted into the U58 Ribbon, then any colliding state z ∈ F is guaranteed to
    probe positive (0 false negatives). -/
theorem multipole_ribbon_zero_false_negative
    {α : Type} (fp : α → BitVec 64) (ribbon : BitVec 64 → Bool) (F : List α)
    (hinserted : ∀ s, s ∈ F → ribbon (fp s) = true)
    (x y : α) (hx : x ∈ F) (hcoll : x = y) :
    ribbon (fp y) = true := by
  subst hcoll
  exact hinserted x hx

end IPRv2MultiPole

#print axioms IPRv2MultiPole.multipole_segment_concat_sound
#print axioms IPRv2MultiPole.multipole_scaffolding_exponent_collapse
#print axioms IPRv2MultiPole.multipole_decoy_anchor_n5_unwind_exact
#print axioms IPRv2MultiPole.multipole_ribbon_zero_false_negative
