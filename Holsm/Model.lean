module

public import Holsm.OnSites
public import Holsm.Shape
public import Holsm.MeshSize
public import Holsm.Embed
public import Holsm.Orbitals
public import Holsm.Sector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]

namespace Period
variable (p : Period)

def line := (shortest_exists p.surj).choose
def cut := (nearest_exists p.surj).choose
def d := disp p.line

lemma shortest : Shortest p.q p.line := (shortest_exists p.surj).choose_spec
lemma nearest : Nearest p.q p.cut := (nearest_exists p.surj).choose_spec

end Period

variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

/-- A convenient common bound, chosen once per interaction. -/
structure Bounds (A : Model σ ι) (J : ℝ) : Prop where
  floor : 10^20 ≤ J
  support : ∀ s : ↥A.S, ‖xy s‖ ≤ J
  energy : ‖A.h‖ ≤ J
  amount : ∀ a, ‖A.n a‖ ≤ J
  offset : ∀ a, ‖A.ρ a‖ ≤ J
  atoms : (Fintype.card ι : ℝ) ≤ J

lemma bounds_exist (A : Model σ ι) (M : ℝ) : ∃ J ≥ M, Bounds A J := by
  let L := ‖fun z : ↥A.S => xy z‖
  let R := 10^20 + L + ‖A.h‖ + ‖A.n‖ + ‖A.ρ‖ + (Fintype.card ι : ℝ)
  have hL : 0 ≤ L := norm_nonneg _
  have hc := Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)
  have ht : R ≤ max M R := le_max_right ..
  have hn := norm_nonneg A.n
  have hh := norm_nonneg A.h
  have hp := norm_nonneg A.ρ
  unfold R at ht
  refine ⟨max M R,le_max_left ..,?_⟩
  constructor <;> intros
  · linarith
  · exact (norm_le_pi_norm (fun z : ↥A.S => xy z) _).trans (by change L ≤ _; linarith)
  · linarith
  · exact (norm_le_pi_norm A.n _).trans (by linarith)
  · exact (norm_le_pi_norm A.ρ _).trans (by linarith)
  · linarith

lemma Bounds.one (h : Bounds A J) : 1 ≤ J := by linarith [h.floor]
lemma Bounds.pos (h : Bounds A J) : 0 < J := zero_lt_one.trans_le h.one

/-- Only a microscopic lower cutoff on the shortest period. -/
structure Room (A : Model σ ι) (p : Period) (J : ℝ) : Prop where
  size : Bounds A J
  space : NoWrap p.q (8*J)

structure Regular (A : Model σ ι) (p : Period) (J : ℝ) : Prop where
  size : Bounds A J
  space : NoWrap p.q (side p.G/J)
  large : 8*J ≤ side p.G/J

lemma Regular.room (a : Regular A p J) : Room A p J := ⟨a.size,a.space.mono a.large⟩

lemma Regular.shape (a : Regular A p J) : Shape p.q J :=
  ⟨p.surj,a.size.one,by linarith [a.size.one,a.large],a.space⟩

namespace Room

variable (a : Room A p J)

include a in
lemma grid : Grid p.d J :=
  p.shortest.grid (a.space.mono (by linarith [a.size.one])) a.size.floor

def cluster (a : Room A p J) (x : p.G) : ↥A.S ↪ p.G where
  toFun u := x+p.q u
  inj' := fun u v huv => Subtype.ext
    (a.space.injective (add_left_cancel huv) (by linarith [a.size.support u,a.size.support v,a.size.pos]))

def term (a : Room A p J) (x : p.G) := onSites σ (a.cluster x) A.h

end Room

end Spin

end Holsm
