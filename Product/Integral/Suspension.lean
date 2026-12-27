module

public import Product.Integral.Subdivision
public import Product.Integral.Prism

@[expose] public section

/-!
# Suspension with integral coefficients

Integral coefficients for the singular chain model in `WildKnot.Singular`.
The underlying simplices, their affine reparametrizations and the ordinary
simplex equivalence are shared with the rational theory.
-/

namespace WildKnot.Integral
noncomputable section

open Set NNReal Topology Filter
open WildKnot.Singular (Simplex Orthant Param cancel ins ins_comm ins_sum mass
  mass_cont mass_smul ordinary ordinary_face slice within_iff mapSimplex mapSimplex_face
  Couple ratio ratio_nonneg eventually_within)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B U V : Set E} {n : ℕ}

abbrev small (n : ℕ) (A B : Set E) := onSet n A ⊔ onSet n B

theorem small_op (p : Affine.C n m) {x : Chain E n} (hx : x ∈ small n A B) :
    op p x ∈ small m A B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,op_mem _ ha,_,op_mem _ hb,rfl⟩

theorem small_adjust_aux (k : ℕ) (x : Chain E (n+1)) (hx : x ∈ onSet (n+1) (A ∪ B))
    (hd : boundary n x ∈ small n A B)
    (hk : (subdivide (n+1))^[k] x ∈ small (n+1) A B) :
    ∃ p ∈ onSet (n+2) (A ∪ B), x - boundary (n+1) p ∈ small (n+1) A B := by
  induction k generalizing x with
  | zero => exact ⟨0,zero_mem _,by simpa using hk⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hd' : boundary n (subdivide (n+1) x) ∈ small n A B := by
      rw [boundary_subdivide]
      exact small_op _ hd
    obtain ⟨p,hp,he⟩ := ih _ (op_mem _ hx) hd' hk
    refine ⟨H (n+1) x + p,add_mem (op_mem _ hx) hp,?_⟩
    have he' : x - boundary (n+1) (H (n+1) x + p) =
        (subdivide (n+1) x - boundary (n+1) p) + H n (boundary n x) := by
      rw [map_add,eq_sub_iff_add_eq.mpr (homotopy x)]
      abel
    rw [he']
    exact add_mem he (small_op _ hd)

theorem small_adjust (ha : IsOpen A) (hb : IsOpen B) (x : Chain E (n+1))
    (hx : x ∈ onSet (n+1) (A ∪ B)) (hd : boundary n x ∈ small n A B) :
    ∃ p ∈ onSet (n+2) (A ∪ B), x - boundary (n+1) p ∈ small (n+1) A B := by
  let e := Function.Embedding.refl E
  have he : IsEmbedding e := IsEmbedding.id
  have he' (U : Set E) : e '' U = U := image_id _
  obtain ⟨k,hk⟩ := (subdivision he).shrink _ A B ha hb x
    (show x ∈ onSet _ (e '' (A ∪ B)) by rw [he'];exact hx)
  apply small_adjust_aux k x hx hd
  obtain ⟨a,ha,b,hb,h⟩ := AddSubgroup.mem_sup.mp hk
  change a ∈ onSet _ (e '' A) at ha
  change b ∈ onSet _ (e '' B) at hb
  rw [he'] at ha hb
  exact Submodule.mem_sup.mpr ⟨_,ha,_,hb,h⟩

theorem onSet_both {x : Chain E n} (ha : x ∈ onSet n A) (hb : x ∈ onSet n B) :
    x ∈ onSet n (A ∩ B) :=
  fun σ hσ u hu => ⟨ha σ hσ u hu,hb σ hσ u hu⟩

theorem cut_filling (ha : IsOpen A) (hb : IsOpen B) (hu : IsOpen U) (hv : IsOpen V)
    (hua : U ⊆ A) (hvb : V ⊆ B)
    {c : Chain E (n+1)} {a b : Chain E (n+2)}
    (hA : a ∈ onSet (n+2) A) (hB : b ∈ onSet (n+2) B)
    (hU : c - boundary (n+1) a ∈ onSet (n+1) U)
    (hV : c - boundary (n+1) b ∈ onSet (n+1) V)
    (h : BoundsRel (A ∪ B) (U ∪ V) (a - b)) :
    BoundsRel (A ∩ B) (U ∩ V) c := by
  obtain ⟨p,hp,hr⟩ := h
  have hdr : boundary (n+1) (a - b - boundary (n+2) p) ∈ small (n+1) U V := by
    rw [map_sub,map_sub,square,sub_zero]
    exact Submodule.mem_sup.mpr ⟨_,neg_mem hU,_,hV,by abel⟩
  obtain ⟨q,hq,hsmall⟩ := small_adjust hu hv _ hr hdr
  obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp hsmall
  have hd : boundary (n+2) (p+q) ∈ small (n+2) A B := by
    refine Submodule.mem_sup.mpr ⟨a-u,sub_mem hA (onSet_mono hua hu'),
      -b-v,sub_mem (neg_mem hB) (onSet_mono hvb hv'),?_⟩
    rw [map_add,show a-u+(-b-v) = a-b-(u+v) by abel,he]
    abel
  obtain ⟨w,_,hw⟩ := small_adjust ha hb _ (add_mem hp (onSet_mono (union_subset_union hua hvb) hq)) hd
  obtain ⟨s,hs,t,ht,he'⟩ := Submodule.mem_sup.mp hw
  have heq : a - boundary (n+2) s - u = b + boundary (n+2) t + v := by
    have e := congrArg (boundary (n+2)) he'
    rw [map_add,map_sub,map_add,square,sub_zero] at e
    have er : a - b - (boundary (n+2) s + boundary (n+2) t) = u+v := by
      rw [e,he]
      abel
    calc
      _ = b + boundary (n+2) t +
          (a - b - (boundary (n+2) s + boundary (n+2) t)) - u := by abel
      _ = _ := by rw [er]; abel
  refine ⟨a - boundary (n+2) s - u,onSet_both
    (sub_mem (sub_mem hA (boundary_mem hs)) (onSet_mono hua hu')) ?_,onSet_both ?_ ?_⟩
  · rw [heq]
    exact add_mem (add_mem hB (boundary_mem ht)) (onSet_mono hvb hv')
  · rw [map_sub,map_sub,square,sub_zero,sub_sub_eq_add_sub]
    convert add_mem hU (boundary_mem hu') using 1
    abel
  · rw [heq,map_add,map_add,square,add_zero,← sub_sub]
    exact sub_mem hV (boundary_mem hv')

end

section

open WildKnot.Singular (full ends above below susp above_open below_open
  above_union_below above_inter_below level project sweep project_maps)

variable {E : Type} {n : ℕ} {X Y : Set E} {R : ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E]

def half (R : ℝ) (n : ℕ) : Chain E n →ₗ[ℤ] Chain (ℝ × E) (n+1) :=
  -prism (sweep R) n

def suspend (R : ℝ) (n : ℕ) : Chain E n →ₗ[ℤ] Chain (ℝ × E) (n+1) :=
  half R n - half (-R) n

theorem push_project_level (x : Chain E n) :
    push project n (push (level R) n x) = x := by
  have he (σ : Simplex E n) : mapSimplex project (mapSimplex (level R) σ) = σ := by
    apply ordinary.injective
    rw [mapSimplex,mapSimplex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single σ q =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    change q • push _ _ (push _ _ (gen σ)) = q • gen σ
    rw [push_gen,push_gen,he]

theorem project_bounds {x : Chain E (n+1)}
    (h : BoundsRel (full X) (full Y) (push (level R) (n+1) x)) :
    BoundsRel X Y x := by
  obtain ⟨p,hp,he⟩ := h
  have hs := push_mem project (project_maps Y) he
  rw [map_sub,push_project_level,← push_boundary] at hs
  have ht := push_mem project (project_maps X) hp
  exact ⟨_,ht,hs⟩

theorem half_identity (R : ℝ) (x : Chain E (n+1)) :
    push (level 0) (n+1) x - boundary (n+1) (half R (n+1) x) =
      push (level R) (n+1) x + half R n (boundary n x) := by
  have he := prism_identity (sweep R) x
  have h1 : atTime (sweep R) 1 = (level R : C(E, ℝ × E)) := by
    ext x <;> simp [sweep,atTime,level]
  have h0 : atTime (sweep R) 0 = (level 0 : C(E, ℝ × E)) := by
    ext x <;> simp [sweep,atTime,level]
  rw [h1,h0] at he
  rw [half,half,LinearMap.neg_apply,LinearMap.neg_apply,map_neg,eq_sub_iff_add_eq.mpr he]
  abel

theorem half_mem (R : ℝ) {x : Chain E n} (hx : x ∈ onSet n X) :
    half R n x ∈ onSet (n+1) (full X) :=
  by
    rw [half,LinearMap.neg_apply]
    have hm := prism_mem (sweep R) (B := full X) (fun _ _ _ hy => hy) hx
    exact neg_mem hm

theorem suspend_mem (R : ℝ) {x : Chain E n} (hx : x ∈ onSet n X) :
    suspend R n x ∈ onSet (n+1) (full X) :=
  sub_mem (half_mem _ hx) (half_mem _ hx)

theorem boundary_suspend (R : ℝ) {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X)
    (hdx : boundary n x ∈ onSet n Y) :
    boundary (n+1) (suspend R (n+1) x) ∈ onSet (n+1) (ends R X Y) := by
  have he : boundary (n+1) (suspend R (n+1) x) =
      (push (level (-R)) (n+1) x + half (-R) n (boundary n x)) -
      (push (level R) (n+1) x + half R n (boundary n x)) := by
    rw [← half_identity,← half_identity,suspend,LinearMap.sub_apply,map_sub]
    abel
  have hy : full Y ⊆ ends R X Y := fun _ h => Or.inl h
  have hp (r : ℝ) (h : R ≤ |r|) : MapsTo (level r) X (ends R X Y) :=
    fun _ hz => Or.inr ⟨hz,h⟩
  rw [he]
  exact sub_mem (add_mem (push_mem _ (hp (-R) (by rw [abs_neg];exact le_abs_self _)) hx)
    (onSet_mono hy (half_mem _ hdx))) (add_mem (push_mem _ (hp _ (le_abs_self R)) hx)
    (onSet_mono hy (half_mem _ hdx)))

/-- Injectivity of suspension on relative singular homology of open sets. -/
theorem desuspend (hX : IsOpen X) (hY : IsOpen Y) (hyx : Y ⊆ X) (hr : 0 < R)
    {x : Chain E (n+1)} (hx : x ∈ onSet (n+1) X) (hdx : boundary n x ∈ onSet n Y)
    (h : BoundsRel (susp X) (susp Y) (suspend R (n+1) x)) :
    BoundsRel X Y x := by
  have hu : push (level 0) (n+1) x - boundary (n+1) (half R (n+1) x)
      ∈ onSet (n+1) (above Y) := by
    rw [half_identity]
    exact add_mem (push_mem _ (fun _ _ => Or.inl hr) hx)
      (onSet_mono (fun _ h => Or.inr h) (half_mem _ hdx))
  have hv : push (level 0) (n+1) x - boundary (n+1) (half (-R) (n+1) x)
      ∈ onSet (n+1) (below Y) := by
    rw [half_identity]
    exact add_mem (push_mem _ (fun _ _ => Or.inl (neg_neg_of_pos hr)) hx)
      (onSet_mono (fun _ h => Or.inr h) (half_mem _ hdx))
  rw [← above_union_below,← above_union_below] at h
  have he := cut_filling (above_open hX) (below_open hX) (above_open hY) (below_open hY)
    (fun _ h => Or.imp_right (@hyx _) h) (fun _ h => Or.imp_right (@hyx _) h)
    (onSet_mono (fun _ h => Or.inr h) (half_mem R hx))
    (onSet_mono (fun _ h => Or.inr h) (half_mem (-R) hx)) hu hv h
  rw [above_inter_below,above_inter_below] at he
  exact project_bounds he

end

end
end WildKnot.Integral
