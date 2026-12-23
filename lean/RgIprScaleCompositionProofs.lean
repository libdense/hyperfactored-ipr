/-
  RgIprScaleCompositionProofs.lean — Pillar RG1a Formal Proof Spine (Lean 4.37.1)

  Pure-kernel proofs (zero Mathlib, zero sorryAx, zero native_decide,
  zero Lean.ofReduceBool, zero custom axioms) establishing:
    1. rg_macro_composition_sound:
       Composing r legal micro-steps into 1 macro-step and chaining n macro-steps
       produces an exact length-(n * r) reachable micro-trajectory.
    2. rg_multiscale_pyramid_sound:
       3-scale coarse-to-fine temporal refinement (Scale 2 -> Scale 1 -> Scale 0)
       with coarsening factors r2, r1 yields exact ReachN (L2 * (r2 * r1)) reachability.
    3. rg_macro_exact_involution:
       Composing invertible N3b micro-operators yields an exact bijective macro-operator
       whose reversed inverse list is both left and right inverse (enabling t < 0
       prehistory search at every coarse scale).
    4. rg_bad_macro_n5_unwind_exact:
       Injecting and unwinding adversarial unexpandable macros via N5 involutory XOR
       leaves all valid macros untouched during search and restores the slab bit-for-bit.
-/

namespace RgIprScaleComposition

/-- Exact n-step reachability over an arbitrary directed transition relation. -/
inductive ReachN {α : Type} (Step : α → α → Prop) : Nat → α → α → Prop
  | zero (x : α) : ReachN Step 0 x x
  | succ {n : Nat} {x y z : α} : Step x y → ReachN Step n y z → ReachN Step (n + 1) x z

theorem reachN_trans {α : Type} {Step : α → α → Prop} :
    ∀ {a b : Nat} {x y z : α},
      ReachN Step a x y → ReachN Step b y z → ReachN Step (a + b) x z
  | 0, _, _, _, _, ReachN.zero _, h2 => by simpa using h2
  | a + 1, b, x, y, z, ReachN.succ hstep h1, h2 => by
    have hrec := reachN_trans h1 h2
    have heq : (a + 1) + b = (a + b) + 1 := by omega
    rw [heq]
    exact ReachN.succ hstep hrec

/-- A macro step of width r is a relation whose single step corresponds to r micro steps. -/
def MacroStep {α : Type} (MicroStep : α → α → Prop) (r : Nat) (x y : α) : Prop :=
  ReachN MicroStep r x y

/-- THEOREM 1 (RG Macro Composition Soundness):
    Any n-step path in the coarsened relation MacroStep MicroStep r expands into an
    exact length-(n * r) micro-step trajectory in MicroStep. -/
theorem rg_macro_composition_sound {α : Type} (MicroStep : α → α → Prop) (r : Nat) :
    ∀ {n : Nat} {x y : α},
      ReachN (MacroStep MicroStep r) n x y → ReachN MicroStep (n * r) x y
  | 0, x, _, ReachN.zero _ => by
    simpa using (ReachN.zero (Step := MicroStep) x)
  | n + 1, x, z, ReachN.succ hmacro hrest => by
    have hmicro_rest := rg_macro_composition_sound MicroStep r hrest
    have htot := reachN_trans hmacro hmicro_rest
    have heq : r + n * r = (n + 1) * r := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [heq] at htot
    exact htot

/-- THEOREM 2 (3-Scale Temporal Pyramid Refinement Soundness):
    If Scale 2 (macro, coarsening factor r2 over Scale 1) reaches g from x0 in L2 steps,
    where each Scale 1 (meso) step refines to r1 Scale 0 (micro) steps, then x0 reaches g
    in exactly L2 * (r2 * r1) legal micro-steps. -/
theorem rg_multiscale_pyramid_sound {α : Type} (MicroStep : α → α → Prop) (r1 r2 L2 : Nat)
    {x0 g : α}
    (hcoarse : ReachN (MacroStep (MacroStep MicroStep r1) r2) L2 x0 g) :
    ReachN MicroStep (L2 * (r2 * r1)) x0 g := by
  have hmeso : ReachN (MacroStep MicroStep r1) (L2 * r2) x0 g :=
    rg_macro_composition_sound (MacroStep MicroStep r1) r2 hcoarse
  have hmicro : ReachN MicroStep ((L2 * r2) * r1) x0 g :=
    rg_macro_composition_sound MicroStep r1 hmeso
  rw [Nat.mul_assoc] at hmicro
  exact hmicro

/-- An invertible N3b micro-operator pair (fwd, bwd). -/
structure InvMicroOp (α : Type) where
  fwd : α → α
  bwd : α → α
  left_inv  : ∀ x, bwd (fwd x) = x
  right_inv : ∀ y, fwd (bwd y) = y

/-- Forward composition of a list of micro-operators (head applied first). -/
def compFwd {α : Type} : List (InvMicroOp α) → α → α
  | [], x => x
  | op :: rest, x => compFwd rest (op.fwd x)

/-- Exact backward composition (reverses order: applies rest inverse first, then op.bwd). -/
def compBwd {α : Type} : List (InvMicroOp α) → α → α
  | [], y => y
  | op :: rest, y => op.bwd (compBwd rest y)

/-- THEOREM 3 (Exact N3b Macro-Operator Involution for Coarse t < 0 Prehistory):
    Composing ANY finite sequence of invertible micro-operators yields an exact
    left- and right-invertible macro-operator, justifying exact t < 0 bidirectional
    prehistory expansion at every coarse temporal scale. -/
theorem rg_macro_exact_involution {α : Type} :
    ∀ (ops : List (InvMicroOp α)),
      (∀ x : α, compBwd ops (compFwd ops x) = x) ∧
      (∀ y : α, compFwd ops (compBwd ops y) = y)
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | op :: rest => by
    obtain ⟨ihL, ihR⟩ := rg_macro_exact_involution rest
    constructor
    · intro x
      simp only [compFwd, compBwd]
      rw [ihL (op.fwd x), op.left_inv x]
    · intro y
      simp only [compFwd, compBwd]
      rw [op.right_inv (compBwd rest y), ihR y]

/-- THEOREM 4 (Bad-Macro Quarantine Isolation & Exact N5 Involutory XOR Unwind):
    Injecting adversarial unexpandable macros into a P-slot coarse skeleton slab
    via isBad-masked XOR deltas leaves every valid macro bit-identically untouched
    during search, and replaying the N5 XOR delta restores the ENTIRE slab (memcmp == 0). -/
theorem rg_bad_macro_n5_unwind_exact
    {P : Nat} (slab delta : Fin P → BitVec 64) (isBad : Fin P → Bool) :
    let masked := fun i => if isBad i then delta i else 0#64
    let patched := fun i => slab i ^^^ masked i
    let unwound := fun i => patched i ^^^ masked i
    (∀ i : Fin P, isBad i = false → patched i = slab i) ∧
    (∀ i : Fin P, unwound i = slab i) := by
  intro masked patched unwound
  constructor
  · intro i hgood
    simp only [patched, masked, hgood, Bool.false_eq_true, ite_false, BitVec.xor_zero]
  · intro i
    simp only [unwound, patched]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end RgIprScaleComposition

#print axioms RgIprScaleComposition.rg_macro_composition_sound
#print axioms RgIprScaleComposition.rg_multiscale_pyramid_sound
#print axioms RgIprScaleComposition.rg_macro_exact_involution
#print axioms RgIprScaleComposition.rg_bad_macro_n5_unwind_exact
