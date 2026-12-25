module

public import WildKnot.Main
public import WildKnot.TubeLiftPatternOpen
public import WildKnot.PathBarHomotopy

@[expose] public section

/-!
# A block in the embedded limit, including all its intermediate layers

The recursive construction retains only the endpoint of a block. Recover
the actual intermediate stages, identify their closed layers with the
cyclic complement up to homotopy, and take open covers with annular overlaps.
All sets used in this decomposition miss both the limiting knot and the axis.
-/

namespace WildKnot.Clasp
open TubeLift TubeLift.Collar Topology Set PathBar
noncomputable section

variable {r n : ℕ} {s t : Stage}

/-- A finite chart sequence witnessing all single insertions of a block. -/
structure Run (s t : Stage) (r n : ℕ) where
  atStage : Fin (n+1) → Stage
  first : atStage 0 = s
  last : atStage (Fin.last n) = t
  next : ∀ j : Fin n, step tube Wall.framing r (atStage j.castSucc) (atStage j.succ)

theorem run_exists (h : (placement tube Wall.framing).Steps r n s t) :
    Nonempty (Run s t r n) := by
  induction n generalizing s with
  | zero => exact ⟨⟨fun _ => s,rfl,h,Fin.elim0⟩⟩
  | succ n ih =>
    obtain ⟨v,hv,hh⟩ := h
    obtain ⟨B⟩ := ih hh
    refine ⟨⟨Fin.cons s B.atStage,Fin.cons_zero _ _,?_,?_⟩⟩
    · rw [Fin.cons_last,B.last]
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,B.first]
        exact hv
      | succ i =>
        rw [← Fin.succ_castSucc,Fin.cons_succ,Fin.cons_succ]
        exact B.next i

def degree (i : ℕ) := (exampleBranch.stages (i+1)).degree

theorem degree_pos (i : ℕ) : 0 < degree i :=
  lt_of_le_of_lt (Nat.zero_le _) (exampleBranch.branch.degrees (Nat.lt_succ_self i))

instance degree_ne (i : ℕ) : NeZero (degree i) := ⟨(degree_pos i).ne'⟩

def run (i : ℕ) : Run (exampleBranch.stages i) (exampleBranch.stages (i+1)) (degree i) (i+1) :=
  Classical.choice (run_exists (exampleBranch.branch.step i))

namespace Run
variable (R : Run s t r n)

theorem tucked (j : Fin n) : Tucked (R.atStage j.castSucc) (R.atStage j.succ) :=
  tucked_step (R.next j)

theorem nested : Antitone (fun j => range (R.atStage j).chart) :=
  Fin.antitone_iff_succ_le.mpr fun j => (R.tucked j).inside.trans interior_subset

theorem core_nested : Antitone (fun j => closedCore (R.atStage j)) :=
  Fin.antitone_iff_succ_le.mpr fun j => (core_subset _).trans (R.tucked j)

def innerScale (j : Fin n) : Scale := (R.next j).2.2.choose
def outerScale (j : Fin n) : Scale := (R.next j).2.2.choose_spec.choose

theorem insertion (j : Fin n) :
    (R.atStage j.succ).chart = (R.atStage j.castSucc).chart.comp
      (tube.insert r (Wall.framing r) (R.innerScale j) (R.outerScale j)) :=
  (R.next j).2.2.choose_spec.choose_spec

variable [NeZero r]

def identify (j : Fin n) : ContinuousMap.HomotopyEquiv
    (layer (R.atStage j.castSucc) (R.atStage j.succ)) (Cyclic.Upstairs r) :=
  Cyclic.between r (Wall.framing r) (R.innerScale j) (R.outerScale j)
    (R.insertion j) (Stage.chart_mem_interior _) (tube.insert_mem_interior (NeZero.pos r) _ _ _)

/-- Ordinary twisted singular chains on a geometric layer with the
coefficient system pulled back from its cyclic model. -/
abbrev chains (j : Fin n) (sign : Bool) :=
  Total.complex ((Cyclic.projection r).comp (R.identify j).toFun) Wall.epi.routes
    (Wall.epi.localSystem r sign).χ

def into (j : Fin n) (sign : Bool) : MV.Into (Wall.epi.total r sign) (R.chains j sign) :=
  Total.into _ _ _ (R.identify j)

theorem nonzero (j : Fin n) (sign : Bool) : Nontrivial (R.chains j sign).H₁ :=
  (R.into j sign).nonzero (finite_lift r sign)

end Run

/-- The actual complement used for the block cuts. -/
def complement : Set (ℂ × ℝ) := AngularAxis.standard.domain \ range knot

theorem in_core_all (i : ℕ) : range knot ⊆ closedCore (exampleBranch.stages i) := by
  have h : range knot ⊆ range (exampleBranch.stages (i+1)).chart := by
    rw [knot,exampleBranch.branch.image]
    exact iInter_subset _ (i+1)
  have he := (run i).nested (Fin.le_last (0 : Fin (i+1)).succ)
  have hh := (run i).tucked 0
  dsimp only at he
  rw [(run i).last] at he
  rw [Fin.castSucc_zero,(run i).first] at hh
  exact (h.trans he).trans hh

variable (i : ℕ)
abbrev stage := (run i).atStage

theorem stage_core (j : Fin (i+2)) : range knot ⊆ closedCore (stage i j) := by
  have h := (run i).core_nested (Fin.le_last j)
  dsimp only at h
  rw [(run i).last] at h
  exact (in_core_all (i+1)).trans h

theorem stage_inside (j : Fin (i+2)) : range (stage i j).chart ⊆ AngularAxis.standard.domain := by
  have h := (run i).nested (Fin.zero_le j)
  dsimp only at h
  rw [(run i).first] at h
  have h' : range (exampleBranch.stages i).chart ⊆ range (exampleBranch.stages 0).chart :=
    exampleBranch.branch.nested (Nat.zero_le _)
  rw [show exampleBranch.stages 0 = start from exampleBranch.branch.start] at h'
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h' (h (mem_range_self x))
  rw [← hy]
  exact (AngularAxis.standard_chart y).1

def insideCut (j : Fin (i+2)) := interior (range (stage i j).chart) \ range knot
def outsideCut := AngularAxis.standard.domain \ closedCore (stage i 0)
def region (j : Fin (i+1)) := openLayer (stage i j.castSucc) (stage i j.succ)

theorem outer_cover : outsideCut i ∪ insideCut i 0 = complement := by
  ext x
  have h₁ := stage_core i 0
  have h₂ := core_inside (stage i 0)
  have h₃ := stage_inside i 0
  unfold outsideCut insideCut complement
  grind [interior_subset]

theorem outer_overlap : outsideCut i ∩ insideCut i 0 = band (stage i 0) := by
  ext x
  have h₁ := stage_core i 0
  have h₂ := stage_inside i 0
  unfold outsideCut insideCut band
  grind [interior_subset]

theorem region_inside (j : Fin (i+1)) : region i j ⊆ complement := by
  intro x hx
  exact ⟨stage_inside i _ (interior_subset hx.1),fun hk => hx.2 (stage_core i _ hk)⟩

theorem region_cover (j : Fin (i+1)) :
    region i j ∪ insideCut i j.succ = insideCut i j.castSucc := by
  unfold insideCut
  have eq := ((run i).tucked j).cover
  rw [← eq]
  rw [Set.union_sdiff_distrib]
  have eq' : region i j \ range knot = region i j := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,(region_inside i j h).2⟩⟩
  exact congrArg (fun S => S ∪ (interior (range (stage i j.succ).chart) \ range knot)) eq'.symm

theorem region_overlap (j : Fin (i+1)) :
    region i j ∩ insideCut i j.succ = band (stage i j.succ) := by
  rw [← ((run i).tucked j).overlap]
  ext x
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · exact fun h => ⟨h.1,h.2,(region_inside i j h.1).2⟩

end
end WildKnot.Clasp
