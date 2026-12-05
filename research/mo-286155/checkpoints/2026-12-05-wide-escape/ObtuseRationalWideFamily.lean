import ObtuseRationalIntervalSearch

namespace OMA.S_mo_286155.ObtuseRationalWideFamily

open ObtuseRationalEscapeChecks ObtuseRationalIntervalSearch
open TrapezoidBase MirrorInteriorLeg MirrorTipConventions
open ReflectingBranchCertificate (QPoint point)

private def segment (a b : QPoint) (different : a≠b) : QMirror := ⟨a,b,different⟩

private def left (s : ℚ) : QMirror :=
  segment (9*s,-1) (-72*s,8) (by
    intro same
    have y := congrArg Prod.snd same
    norm_num at y)

private def right (s : ℚ) : QMirror :=
  segment (s/5,1/40) (64*s,8) (by
    intro same
    have y := congrArg Prod.snd same
    norm_num at y)

private def lower (s : ℚ) (wide : 1≤s) : QMirror :=
  segment (-9*s+1/100,1) (8*s-1/100,1) (by
    intro same
    have x := congrArg Prod.fst same
    change -9*s+1/100=8*s-1/100 at x
    linarith only [wide,x])

private def upper (s : ℚ) (wide : 1≤s) : QMirror :=
  segment (-63*s+1/100,7) (56*s-1/100,7) (by
    intro same
    have x := congrArg Prod.fst same
    change -63*s+1/100=56*s-1/100 at x
    linarith only [wide,x])

/-- Keep the two horizontal gaps fixed while widening the obtuse triangle. -/
def layout (s : ℚ) (wide : 1≤s) (i : Fin 4) : QMirror :=
  if i=0 then left s else if i=1 then right s else if i=2 then lower s wide else upper s wide

def source (s : ℚ) : QPoint := (686/125*s,49/50)

private theorem at_left (s : ℚ) (wide : 1≤s) : layout s wide 0=left s := rfl
private theorem at_right (s : ℚ) (wide : 1≤s) : layout s wide 1=right s := rfl
private theorem at_lower (s : ℚ) (wide : 1≤s) : layout s wide 2=lower s wide := rfl
private theorem at_upper (s : ℚ) (wide : 1≤s) : layout s wide 3=upper s wide := rfl

theorem layout_geometry (s : ℚ) (wide : 1≤s) :
    Layout (fun i => (layout s wide i).real) (-9*(s:ℝ)) (8*(s:ℝ)) 1 7 := by
  constructor <;>
    norm_num [at_left,at_right,at_lower,at_upper,left,right,lower,upper,segment,QMirror.real,point,side,base] <;>
    first | (constructor <;> ring) | ring

theorem source_in_triangle (s : ℚ) (wide : 1≤s) :
    0<(point (source s)).2 ∧ (point (source s)).2<1 ∧
      (-9*(s:ℝ))*(point (source s)).2<(point (source s)).1 ∧
      (point (source s)).1<(8*(s:ℝ))*(point (source s)).2 ∧
      dot ((-9*(s:ℝ)),1) ((8*(s:ℝ)),1)<0 := by
  have hs : 1≤(s:ℝ) := by exact_mod_cast wide
  norm_num [source,point,dot]
  refine ⟨by linarith only [hs],by linarith only [hs],?_⟩
  nlinarith only [hs,sq_nonneg ((s:ℝ)-1)]

@[simp] private theorem fin_three : (3 : Fin 4).val=3 := rfl

private theorem member_bounds (s : ℚ) (wide : 1≤s) (i : Fin 4) {z : Point}
    (member : z∈(layout s wide i).real.closedSegment) :
    match i.val with
    | 0 => z.1 = -9*(s:ℝ)*z.2 ∧ -1≤z.2 ∧ z.2≤8
    | 1 => z.1 = 8*(s:ℝ)*z.2 ∧ 1/40≤z.2 ∧ z.2≤8
    | 2 => z.2=1 ∧ -9*(s:ℝ)+1/100≤z.1 ∧ z.1≤8*(s:ℝ)-1/100
    | _ => z.2=7 ∧ -63*(s:ℝ)+1/100≤z.1 ∧ z.1≤56*(s:ℝ)-1/100 := by
  have hs : 1≤(s:ℝ) := by exact_mod_cast wide
  obtain ⟨t,lo,hi,pos⟩ := member
  have x := congrArg Prod.fst pos
  have y := congrArg Prod.snd pos
  rcases index_values i with rfl | rfl | rfl | rfl
  all_goals norm_num [at_left,at_right,at_lower,at_upper,left,right,lower,upper,segment,QMirror.real,point,
    advance,Mirror.tangent] at x y ⊢
  · rw [x,y]
    exact ⟨by ring,by linarith only [lo],by linarith only [hi]⟩
  · rw [x,y]
    exact ⟨by ring,by linarith only [lo],by linarith only [hi]⟩
  · rw [x,y]
    have width : 0≤(8*(s:ℝ)-1/100)-(-9*(s:ℝ)+1/100) := by linarith only [hs]
    exact ⟨rfl,by linarith only [mul_nonneg lo width],by linarith only [mul_le_of_le_one_left width hi]⟩
  · rw [x,y]
    have width : 0≤(56*(s:ℝ)-1/100)-(-63*(s:ℝ)+1/100) := by linarith only [hs]
    exact ⟨rfl,by linarith only [mul_nonneg lo width],by linarith only [mul_le_of_le_one_left width hi]⟩

theorem layout_disjoint (s : ℚ) (wide : 1≤s) (i j : Fin 4) (distinct : i≠j) :
    Disjoint (layout s wide i).real.closedSegment (layout s wide j).real.closedSegment := by
  apply Set.disjoint_left.mpr
  intro z atI atJ
  have hs : 0<(s:ℝ) := by exact_mod_cast (by linarith only [wide] : 0<s)
  have a := member_bounds s wide i atI
  have b := member_bounds s wide j atJ
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> try exact distinct rfl
  all_goals norm_num at a b
  all_goals obtain ⟨aLine,aLow,aHigh⟩ := a
  all_goals obtain ⟨bLine,bLow,bHigh⟩ := b
  all_goals first
    | rw [aLine] at bLine
      linarith only [aLow,aHigh,bLow,bHigh,aLine,bLine]
    | rw [bLine] at aLine
      linarith only [aLow,aHigh,bLow,bHigh,aLine,bLine]
    | have height : 0<z.2 := by linarith only [aLow,bLow]
      linarith only [aLine,bLine,mul_pos hs height]

def doubleLayout : Fin 4 → QMirror := layout 2 (by decide)
def tripleLayout : Fin 4 → QMirror := layout 3 (by decide)

def doubleWitness : PrunedWitness :=
  ⟨false,false,(List.replicate 26 [0,2]).flatten ++ [0,1],-653/8532⟩

def tripleWitness : PrunedWitness :=
  ⟨false,false,(List.replicate 40 [0,2]).flatten ++ [0,1],-144/2629⟩

theorem double_word_length : doubleWitness.word.length=54 := by decide
theorem triple_word_length : tripleWitness.word.length=82 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem double_witness_checked :
    verifyFrameWitness doubleLayout (source 2) 54 54 doubleWitness=true := by
  decide +kernel

theorem double_witness_escapes :
    EscapesWithReflectingTips (fun i => (doubleLayout i).real)
      ⟨point (source 2),point doubleWitness.direction⟩ := by
  have checked := double_witness_checked
  rw [verify_frame_witness_agrees] at checked
  exact (verify_witness_sound checked).2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem triple_witness_checked :
    verifyFrameWitness tripleLayout (source 3) 82 82 tripleWitness=true := by
  decide +kernel

theorem triple_witness_escapes :
    EscapesWithReflectingTips (fun i => (tripleLayout i).real)
      ⟨point (source 3),point tripleWitness.direction⟩ := by
  have checked := triple_witness_checked
  rw [verify_frame_witness_agrees] at checked
  exact (verify_witness_sound checked).2.2

#print axioms layout_geometry
#print axioms source_in_triangle
#print axioms layout_disjoint
#print axioms double_witness_checked
#print axioms double_witness_escapes
#print axioms triple_witness_checked
#print axioms triple_witness_escapes

end OMA.S_mo_286155.ObtuseRationalWideFamily
