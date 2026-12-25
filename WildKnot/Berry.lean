module

public import WildKnot.BerryMatrix

@[expose] public section

/-!
# Nonvanishing and continuity of a finite Berry amplitude

Given a cyclic list of directions, take the trace of the ordered product
of their spin projectors. Each admissible step preserves nonvanishing of
the matrix product. On closing the list at its initial point the product
is supported on a single line, so its trace is nonzero as well.
-/

namespace WildKnot.Berry
noncomputable section

def ordered (l : List Vector) : Mat := (l.map project).prod

def amplitude (l : List Vector) : ℂ := (ordered l).trace

@[simp] theorem ordered_nil : ordered [] = 1 := rfl

@[simp] theorem ordered_cons (x : Vector) (l : List Vector) :
    ordered (x :: l) = project x * ordered l := rfl

theorem ordered_append (a b : List Vector) :
    ordered (a ++ b) = ordered a * ordered b := by
  rw [ordered,List.map_append,List.prod_append]
  rfl

theorem amplitude_duplicate (a b : List Vector) (x : Vector) :
    amplitude (a ++ x :: x :: b) = amplitude (a ++ x :: b) := by
  simp only [amplitude,ordered_append,ordered_cons,← mul_assoc (project x) (project x),project_sq]

theorem amplitude_tail (l : List Vector) (x : Vector) :
    amplitude (l ++ [x,x]) = amplitude (l ++ [x]) :=
  amplitude_duplicate l [] x

/-- Repeating the initial point at the end does not change the trace. -/
theorem amplitude_close (x : Vector) (l : List Vector) :
    amplitude (x :: l ++ [x]) = amplitude (x :: l) := by
  rw [amplitude,amplitude,ordered_append,ordered_cons,ordered_cons,ordered_nil,mul_one,
    Matrix.trace_mul_comm,← mul_assoc,project_sq]

theorem ordered_ne {x : Vector} {l : List Vector} (hx : x ≠ 0)
    (h : (x :: l).IsChain Adjacent) : ordered (x :: l) ≠ 0 := by
  induction l generalizing x with
  | nil => simpa using project_ne hx
  | cons y l ih =>
    obtain ⟨hxy,hy⟩ := List.isChain_cons_cons.mp h
    have hn := ih hxy.2.1 hy
    intro hz
    have he := congrArg (project y * ·) hz
    rw [mul_zero,ordered_cons,ordered_cons,← mul_assoc,← mul_assoc,
      compress _ _ (det_zero y),Matrix.smul_mul] at he
    exact (smul_ne_zero (overlap hxy) hn) he

theorem amplitude_nonzero {x : Vector} {l : List Vector} (hx : x ≠ 0)
    (h : (x :: l ++ [x]).IsChain Adjacent) : amplitude (x :: l ++ [x]) ≠ 0 := by
  have hn : ordered (x :: l ++ [x]) ≠ 0 := ordered_ne (x := x) (l := l ++ [x]) hx h
  rw [ordered_append,ordered_cons,ordered_cons,ordered_nil,mul_one,
    compress _ _ (det_zero x)] at hn
  rw [amplitude_close,amplitude,ordered_cons,Matrix.trace_mul_comm]
  intro he
  rw [he,zero_smul] at hn
  exact hn rfl

theorem amplitude_cycle {x : Vector} {l : List Vector} (hx : x ≠ 0)
    (h : (x :: l ++ [x]).IsChain Adjacent) : amplitude (x :: l) ≠ 0 := by
  rw [← amplitude_close]
  exact amplitude_nonzero hx h

theorem continuous_numerator : Continuous numerator := by
  apply continuous_matrix
  intro i j
  have hr := radius_continuous
  fin_cases i <;> fin_cases j <;>
    simp only [numerator,Matrix.of_apply] <;>
    norm_num <;> fun_prop

theorem continuousAt_project {x : Vector} (hx : x ≠ 0) : ContinuousAt project x := by
  have hc : Continuous (fun y : Vector => 2 * (radius y : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp radius_continuous)
  have hn : 2 * (radius x : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (radius_pos hx).ne')
  exact (hc.continuousAt.inv₀ hn).smul continuous_numerator.continuousAt

variable {X ι : Type*} [TopologicalSpace X] {p : X} (l : List ι) (f : ι → X → Vector)
    (hc : ∀ i ∈ l, ContinuousAt (f i) p) (hn : ∀ i ∈ l, f i p ≠ 0)

include hc hn in
theorem continuousAt_ordered :
    ContinuousAt (fun x => ordered (l.map (fun i => f i x))) p := by
  induction l with
  | nil => exact continuousAt_const
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hc hn
    exact ((continuousAt_project hn.1).comp hc.1).mul (ih hc.2 hn.2)

include hc hn in
theorem continuousAt_amplitude :
    ContinuousAt (fun x => amplitude (l.map (fun i => f i x))) p :=
  (continuous_id.matrix_trace (n := Fin 2) (R := ℂ)).continuousAt.comp
    (continuousAt_ordered l f hc hn)

end
end WildKnot.Berry
