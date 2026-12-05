import ObtuseApexRectangle
import ReflectingCornerAims

namespace OMA.S_mo_286155.ObtuseApexAllSpans

open TrapezoidBase MirrorEndpointEvents MirrorTipConventions MirrorInteriorLeg
open ReflectingCornerAims MirrorAffineBounds ObtuseApexChart

def swap (i : Fin 4) : Fin 4 :=
  if i=0 then 1 else if i=1 then 0 else i

private theorem swap_twice (i : Fin 4) : swap (swap i)=i := by
  by_cases zero : i=0
  · subst i
    decide
  by_cases one : i=1
  · subst i
    decide
  · simp [swap,zero,one]

private theorem reindex_follows {ms : Fin 4 → Mirror} {word : List (Fin 4)} {r a : Ray}
    (path : ClosedFollows (fun i => ms (swap i)) word r a) :
    ClosedFollows ms (word.map swap) r a := by
  induction path with
  | nil => exact .nil _
  | @hit i t word r a first _ ih =>
    refine .hit ⟨first.1,?_⟩ ih
    intro j u early hit
    exact first.2 (swap j) u early (by simpa only [swap_twice] using hit)

theorem reindex_escape {ms : Fin 4 → Mirror} {r : Ray}
    (h : EscapesWithReflectingTips (fun i => ms (swap i)) r) :
    EscapesWithReflectingTips ms r := by
  obtain ⟨word,a,path,moving,clear⟩ := h
  exact ⟨word.map swap,a,reindex_follows path,moving,fun j t hit =>
    clear (swap j) t (by simpa only [swap_twice] using hit)⟩

private theorem right_required {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (wide : 1+p*q≤0) (left : p*y<x) (right : x<q*y)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (q*H,H)∈(ms 1).closedSegment ∧
      (x+(H-y)*(q*K-x)/(K-y),H)∈(ms 2).closedSegment := by
  constructor
  · by_contra gap
    apply trap
    refine ⟨(q*H-x,H-y),fun stopped => (sub_pos.mpr below).ne' (congrArg Prod.snd stopped),?_⟩
    exact right_corner_escape geo pNeg qPos yPos below wide left right (Or.inl rfl)
      (fun contra => (geo.heights.ne contra).elim) (fun _ => gap)
  · by_contra gap
    apply trap
    refine ⟨(q*K-x,K-y),fun stopped => (sub_pos.mpr (below.trans geo.heights)).ne'
      (congrArg Prod.snd stopped),?_⟩
    exact right_corner_escape geo pNeg qPos yPos below wide left right (Or.inr rfl)
      (fun _ => gap) (fun contra => (geo.heights.ne contra.symm).elim)

/-- The corner requirements use closed segments and hold even at a
source aligned with multiple unfolded endpoints. -/
theorem corners_of_trap {ms : Fin 4 → Mirror} {p q H K x y : ℝ}
    (geo : Layout ms p q H K) (pNeg : p<0) (qPos : 0<q) (yPos : 0<y) (below : y<H)
    (wide : 1+p*q≤0) (left : p*y<x) (right : x<q*y)
    (trap : ¬∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩) :
    (p*H,H)∈(ms 0).closedSegment ∧
    (x+(H-y)*(p*K-x)/(K-y),H)∈(ms 2).closedSegment ∧
    (x+(H-y)*(q*K-x)/(K-y),H)∈(ms 2).closedSegment := by
  let flip := ObtuseCornerReduction.flip
  let scene (i : Fin 4) := flip.mirror (ms (swap i))
  have layout : Layout scene (-q) (-p) H K := by
    exact ⟨ObtuseCornerReduction.flip_line geo.right,ObtuseCornerReduction.flip_line geo.left,
      ObtuseCornerReduction.flip_base geo.near,ObtuseCornerReduction.flip_base geo.far,geo.heights⟩
  have noEscape : ¬∃ v : Point, v≠(0,0) ∧
      EscapesWithReflectingTips scene ⟨(-x,y),v⟩ := by
    intro result
    obtain ⟨v,moving,escape⟩ := result
    let original : Point := (-v.1,v.2)
    have active : original≠(0,0) := by
      intro zero
      apply moving
      have a := congrArg Prod.fst zero
      have b := congrArg Prod.snd zero
      apply Prod.ext
      · change -v.1=0 at a
        linarith only [a]
      · exact b
    apply trap
    refine ⟨original,active,?_⟩
    apply (MirrorTipFrame.map_tip_escape_iff flip ms ⟨(x,y),original⟩).mp
    have mapped : flip.ray ⟨(x,y),original⟩=(⟨(-x,y),v⟩ : Ray) := by
      unfold MirrorFrame.Frame.ray
      rw [ObtuseCornerReduction.flip_point,ObtuseCornerReduction.flip_vector]
      simp [original]
    rw [mapped]
    exact reindex_escape escape
  obtain ⟨leftCorner,leftAim⟩ := right_required layout (neg_lt_zero.mpr qPos)
    (neg_pos.mpr pNeg) yPos below (by nlinarith only [wide])
    (by nlinarith only [right]) (by nlinarith only [left]) noEscape
  refine ⟨?_,?_,(right_required geo pNeg qPos yPos below wide left right trap).2⟩
  · apply (MirrorFrame.map_closedSegment flip _ (ms 0)).mp
    rw [ObtuseCornerReduction.flip_point]
    simpa [scene,swap,neg_mul] using leftCorner
  · apply (MirrorFrame.map_closedSegment flip _ (ms 2)).mp
    rw [ObtuseCornerReduction.flip_point]
    have eq : -(x+(H-y)*(p*K-x)/(K-y))=-x+(H-y)*((-p)*K-(-x))/(K-y) := by ring
    dsimp only
    rw [eq]
    exact leftAim

private theorem left_covers_interval {m : Mirror} {p : ℝ}
    (apex : (0,0)∈m.closedSegment) (near : (p,1)∈m.closedSegment) :
    ∀ h∈Set.Icc (0:ℝ) (1/4), (p*h,h)∈m.closedSegment := by
  intro h span
  obtain ⟨a,aLow,aHigh,aPoint⟩ := apex
  obtain ⟨b,bLow,bHigh,bPoint⟩ := near
  have rem : 0≤1-h := by linarith only [span.2]
  refine ⟨(1-h)*a+h*b,add_nonneg (mul_nonneg rem aLow) (mul_nonneg span.1 bLow),?_,?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left aHigh rem
    have h₂ := mul_le_mul_of_nonneg_left bHigh span.1
    linarith only [h₁,h₂]
  · calc
      (p*h,h) = (((1-h)*(0:ℝ)+h*p),((1-h)*(0:ℝ)+h*1)) := by ring_nf
      _ = advance m.startPoint m.tangent ((1-h)*a+h*b) := by
        have leftX := congrArg Prod.fst aPoint
        have rightX := congrArg Prod.fst bPoint
        have leftY := congrArg Prod.snd aPoint
        have rightY := congrArg Prod.snd bPoint
        change (0:ℝ)= (advance m.startPoint m.tangent a).1 at leftX
        change p= (advance m.startPoint m.tangent b).1 at rightX
        change (0:ℝ)= (advance m.startPoint m.tangent a).2 at leftY
        change (1:ℝ)= (advance m.startPoint m.tangent b).2 at rightY
        apply Prod.ext
        · dsimp only
          rw [leftX,rightX]
          dsimp [advance]
          ring
        · dsimp only
          calc
            _ = (1-h)*(advance m.startPoint m.tangent a).2+
                h*(advance m.startPoint m.tangent b).2 :=
              congrArg₂ (fun u v : ℝ => (1-h)*u+h*v) leftY rightY
            _ = _ := by dsimp [advance]; ring

/-- For the fixed normalized left support and the given source
rectangle, the four-pair argument rules out every choice of mirror
endpoints, including overhangs of either horizontal mirror. -/
theorem escape_for_all_spans {ms : Fin 4 → Mirror} {q K x y : ℝ}
    (geo : Layout ms (-6) q 1 K) (qLow : (1/6:ℝ)≤q) (qHigh : q≤11/10) (coverage : K≤2 ∨ x+6*y≤9/2)
    (source : sourceBox.contains x y) (inside : x<q*y)
    (apex : (0,0)∈(ms 0).closedSegment) :
    ∃ v : Point, v≠(0,0) ∧ EscapesWithReflectingTips ms ⟨(x,y),v⟩ := by
  by_contra trap
  have qPos : 0<q := (by norm_num : (0:ℝ)<1/6).trans_le qLow
  have b := source
  norm_num [sourceBox,Box.contains] at b
  have yPos : 0<y := (by norm_num : (0:ℝ)<13/20).trans_le b.2.2.1
  have yBelow : y<1 := b.2.2.2.trans_lt (by norm_num)
  have left : (-6)*y<x := by linarith only [b.1,yPos]
  obtain ⟨leftCorner,leftAim,rightAim⟩ := corners_of_trap geo (by norm_num) qPos yPos yBelow
    (by linarith only [qLow]) left inside trap
  have atLeft : ((-6:ℝ),1)∈(ms 0).closedSegment := by simpa using leftCorner
  have near := near_span_from_far_corner_aims geo.near qPos geo.heights coverage source inside leftAim rightAim
  have result := four_pairs_escape ⟨geo,qPos,qHigh,left_covers_interval apex atLeft,near⟩ source inside
  apply trap
  refine ⟨_,?_,result⟩
  intro stopped
  have contradiction := congrArg Prod.fst stopped
  have eq : (-10283280:ℝ)/1874161-x=0 := contradiction
  linarith only [eq,b.1]

#print axioms corners_of_trap
#print axioms escape_for_all_spans

end OMA.S_mo_286155.ObtuseApexAllSpans
