module

public import Holsm.Waves
public import Holsm.SpectralBounds
public import Holsm.Anchor

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

@[simp] lemma norm_north : ‖north‖ = 1 := by simp [north,Prod.norm_def]

/-- Ordered longitudinal optical bounds on the two axes. Frequency,
then wave vector, then Fourier averaging radius are held fixed before
sending volume to infinity. No control of an individual momentum bin
is assumed. Both signs occur in the definition of response. -/
def LongWave (s : ℕ → Source) {J : ℝ} (m : ∀ i, Realized (s i) J) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) 1, ∀ v : Plane, v = axis ∨ v = north → ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ η > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) η, ∀ᶠ i in atTop,
      let S := mesh (s i).d (t • v) δ
      let w := ∑ p ∈ S, response (m i).pos.1 r (four p (s i).probe) (s i).Ω
      w ≤ S.card * (J*r*t^2) ∧ (v = axis → S.card * (r/J*t^2) ≤ w)

structure BulkNet where
  src : ℕ → Source
  J : ℝ
  valid : ∀ i, Realized (src i) J
  large : Tendsto (fun i => side (src i).G) atTop atTop
  wide : Tendsto (fun i => breadth (src i).d) atTop atTop
  cold : Tendsto (fun i => energy (src i).K (src i).Ω) atTop (𝓝 0)
  optical : LongWave src valid

namespace BulkNet

variable (N : BulkNet)

abbrev Vector := ∀ i, (N.src i).E
abbrev Family := ∀ i, Op (N.src i).E
abbrev Modes := ∀ i, AddChar (N.src i).G ℂ

def omega : N.Vector := fun i => (N.src i).Ω
def density (p : N.Modes) : N.Family := fun i => four (p i) (N.src i).probe

def ToPoint (U : Ultrafilter ℕ) (p : N.Modes) (q : Plane) : Prop :=
  ∃ u : ℕ → Plane, Tendsto u (U : Filter ℕ) (𝓝 q) ∧
    ∀ᶠ i in (U : Filter ℕ), matchesAt (N.src i).d (p i) (u i)

def coefficient (v : N.Vector) (F : ℝ → ℝ) (r : ℝ) (i : ℕ)
    (x y : (N.src i).G) : ℂ :=
  ⟪v i,localCorr (N.valid i).pos.1 F r (N.src i).probe x y (v i)⟫_ℂ

def fieldAt (v : N.Vector) (F : ℝ → ℝ) (r : ℝ) (p : Plane) (i : ℕ) :=
  actual (N.src i).d (N.coefficient v F r i) p

def field (U : Ultrafilter ℕ) (v : N.Vector) (F : ℝ → ℝ) : Response :=
  fun r p => ul U (N.fieldAt v F r p)

def op (F : ℝ → ℝ) (r : ℝ) (p : N.Modes) : N.Family :=
  fun i => signed (N.valid i).pos.1 F r (N.density p i)

lemma jone : 1 ≤ N.J := (N.valid 0).micro.grid.one
lemma jpos : 0 < N.J := zero_lt_one.trans_le N.jone

lemma density_star (p : N.Modes) (i : ℕ) :
    star (N.density p i) = N.density (-p) i := by
  simp only [density,four_star,(N.src i).probe_star (N.valid i),Pi.neg_apply]

lemma res_exact (p : N.Modes) (v : N.Vector) (F : ℝ → ℝ) (r : ℝ) (i : ℕ)
    {q : Plane} (hq : matchesAt (N.src i).d (p i) q) :
    energy (N.op F r p i) (v i) = N.fieldAt v F r q i := by
  rw [op,density,energy,corr_eval,fieldAt,actual,waves]
  unfold matchesAt at hq
  simp only [hq,phase,coefficient,wave,mul_one,zero_mul,add_zero]

lemma grid_rate : Tendsto (fun i => N.J / breadth (N.src i).d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop N.wide

variable {N} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

lemma ToPoint.neg (h : N.ToPoint U p x) : N.ToPoint U (-p) (-x) := by
  obtain ⟨u,hu,hp⟩ := h
  exact ⟨-u,hu.neg,hp.mono fun i hi => hi.neg⟩

lemma ToPoint.add (h : N.ToPoint U p x) (h' : N.ToPoint U q y) :
    N.ToPoint U (p+q) (x+y) := by
  obtain ⟨u,hu,hp⟩ := h
  obtain ⟨v,hv,hq⟩ := h'
  exact ⟨u+v,hu.add hv,(hp.and hq).mono fun _ hh => hh.1.add hh.2⟩

lemma ToPoint.sub (h : N.ToPoint U p x) (h' : N.ToPoint U q y) :
    N.ToPoint U (p-q) (x-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add h'.neg

lemma ToPoint.mem (h : N.ToPoint U p x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in (U : Filter ℕ), p i ∈ mesh (N.src i).d x δ := by
  obtain ⟨u,hu,hp⟩ := h
  filter_upwards [hp,Metric.tendsto_nhds.mp hu _ hd] with i hi hh
  rw [dist_eq_norm_sub] at hh
  exact mesh_iff.mpr ⟨u i,hi,hh.le⟩

lemma mode_exists (N : BulkNet) (hU : (U : Filter ℕ) ≤ atTop) (q : Plane) :
    ∃ p : N.Modes, N.ToPoint U p q := by
  have hex (i : ℕ) : ∃ (p : AddChar (N.src i).G ℂ) (u : Plane),
      N.J / breadth (N.src i).d ≤ 1 →
      matchesAt (N.src i).d p u ∧ ‖u-q‖ ≤ N.J / breadth (N.src i).d := by
    by_cases h : N.J / breadth (N.src i).d ≤ 1
    · obtain ⟨p,u,hp⟩ := (N.valid i).micro.grid.point q h
      exact ⟨p,u,fun _ => hp⟩
    · exact ⟨0,0,fun hh => False.elim (h hh)⟩
  choose p u hh using hex
  have hm := N.grid_rate.mono_left hU
  have hs := hm.eventually (ge_mem_nhds zero_lt_one)
  refine ⟨p,u,?_,hs.mono fun i hi => (hh i hi).1⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs,hm.eventually (gt_mem_nhds hε)] with i hi hε'
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (hh i hi).2 hε'

end BulkNet

end Holsm
