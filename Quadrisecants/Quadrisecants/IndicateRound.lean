import Quadrisecants.IndicateCompact
import Quadrisecants.LiftedSplitLoops
import Quadrisecants.LiftedSplitRoads
import Quadrisecants.LiftedSplitReading

/-! On a fixed compact set one mesh suffices for every loop and homotopy.
Rounding gives a homomorphism to the group on grid edges modulo square
relations. Reading its words along paths in the ambient open set recovers
the inclusion homomorphism. -/
namespace Quadrisecants.Indicate
open Set Metric FundamentalGroup LiftedSplit.Grid LiftedSplit.Grid.Twist
noncomputable section
variable {D K U : Set Space} {n : ℕ}

def Close (n : ℕ) (D K : Set Space) : Prop :=
  ∀ x ∈ D, ∃ V : Set Space, Convex ℝ V ∧ V ⊆ K ∧ ∀ q, x ∈ cell n q → cell n q ⊆ V

theorem exists_close (cd : IsCompact D) (sub : D ⊆ interior K) : ∃ n, Close n D K := by
  obtain ⟨δ,hd,h⟩ := lebesgue_number_lemma_of_metric cd
    (fun _ : Unit => isOpen_interior (s := K)) (show D ⊆ ⋃ _ : Unit, interior K from
      fun _ h => mem_iUnion.mpr ⟨(),sub h⟩)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨_,s⟩ := h x hx
  refine ⟨ball x δ,convex_ball _ _,s.trans interior_subset,fun q hq z hz =>
    mem_ball.mpr ((cell_dist hz hq).trans_lt ?_)⟩
  simpa only [div_pow,one_pow] using hn

theorem Close.box (h : Close n D K) (x : Space) (hx : x ∈ D) :
    Box (region n K).faces (anchor n x) := by
  obtain ⟨_,_,s,t⟩ := h x hx
  have sub := (t _ (mem_anchor n x)).trans s
  refine ⟨fun a => (faceCell_cell n (a,anchor n x)).trans sub,fun a => ?_⟩
  have i := faceCell_below n (a,tip (a,anchor n x))
  rw [below_tip] at i
  exact i.trans sub

private theorem path_rep {o : D} (g : FundamentalGroup D o) :
    ∃ p : Path o o, fromPath (.mk p) = g⁻¹ := by
  generalize g⁻¹ = a
  rcases a with ⟨a⟩
  induction a using Path.Homotopic.Quotient.ind with
  | mk p => exact ⟨p,rfl⟩

private def loop {o : D} (g : FundamentalGroup D o) : Path o o := (path_rep g).choose

private theorem loop_eq {o : D} (g : FundamentalGroup D o) :
    fromPath (.mk (loop g)) = g⁻¹ := (path_rep g).choose_spec

def word {o : D} (n : ℕ) (g : FundamentalGroup D o) : Word :=
  trace n (forget (loop g))

theorem Close.product (h : Close n D K) {o : D} (a b : FundamentalGroup D o) :
    Moves (region n K).faces (word n (a*b)) (word n a * word n b) := by
  let p := loop (a*b)
  let q := (loop a).trans (loop b)
  have e : fromPath (.mk p) = fromPath (.mk q) := by
    change fromPath (.mk (loop (a*b))) = fromPath (.mk (loop b)) * fromPath (.mk (loop a))
    rw [loop_eq,loop_eq,loop_eq,mul_inv_rev]
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact (congrArg toPath e)
  let F : C(unitInterval × unitInterval,Space) :=
    ⟨fun z => (H z).val,continuous_subtype_val.comp H.continuous⟩
  have good (z) : Box (region n K).faces (anchor n (F z)) := h.box _ (H z).property
  have eq : Moves (region n K).faces (word n (a*b)) (trace n (forget q)) :=
    (trace_spec n (forget p)).square (trace_spec n (forget q)) F good
      (fun t => congrArg Subtype.val (H.apply_zero t))
      (fun t => congrArg Subtype.val (H.apply_one t))
      (x := o.val) (y := o.val) (fun t => congrArg Subtype.val (H.source t))
      (fun t => congrArg Subtype.val (H.target t))
  apply eq.trans
  have eq' : forget q = (forget (loop a)).trans (forget (loop b)) := Path.map_trans ..
  rw [eq']
  apply (trace_spec n (forget (loop a))).concat (trace_spec n (forget (loop b))) (trace_spec ..)
  rw [← eq']
  exact fun t => h.box _ (q t).property

def Close.toGrid (h : Close n D K) (o : D) : FundamentalGroup D o →* Q (region n K).faces :=
  MonoidHom.mk' (fun g => project (region n K).faces (word n g)) (by
    intro a b
    rw [← map_mul]
    exact project_eq.mpr (h.product a b))

theorem Close.factors (h : Close n D K) (ku : K ⊆ U) (du : D ⊆ U)
    (pc : IsPathConnected U) (o : D) :
    ∃ j : Q (region n K).faces →* FundamentalGroup U (atPt (du o.property)),
      j.comp (h.toGrid o) = inc du o.property := by
  let u := atPt (du o.property)
  obtain ⟨R,_,_⟩ := compatible_roads (Subset.refl U) pc pc u
  let e := MonoidHom.id (FundamentalGroup U u)
  let B := fromRoads R e
  let c := B.read (bridge n u.val)
  let τ := adjusted B n c
  let φ := FreeGroup.lift τ
  have sq (f : Face) (hf : f ∈ (region n K).faces) : φ (first f) = φ (second f) :=
    adjusted_square B n c f (hf.trans ku)
  let j := (relation (region n K).faces).lift φ (fun _ _ mv => Moves.eval mv φ sq)
  refine ⟨j,MonoidHom.ext fun g => ?_⟩
  let p : Path u u := (loop g).map (ContinuousMap.inclusion du).continuous
  have hp : range (forget p) ⊆ U := range_subset_iff.mpr (fun t => (p t).property)
  have near : Near n U (forget p) := by
    intro t
    obtain ⟨V,cv,s,hc⟩ := h _ (loop g t).property
    exact ⟨V,cv,s.trans ku,hc⟩
  have eq := (trace_read B hp near).trans (read_loop R e p)
  change _ = (inc du o.property (fromPath (.mk (loop g))))⁻¹ at eq
  rw [loop_eq,map_inv,inv_inv] at eq
  exact eq

end
end Quadrisecants.Indicate
