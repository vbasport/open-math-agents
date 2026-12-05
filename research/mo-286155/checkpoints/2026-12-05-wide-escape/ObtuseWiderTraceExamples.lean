import ObtuseWideRationalTrace

namespace OMA.S_mo_286155.ObtuseWiderTraceExamples

open ObtuseWideRationalTrace
open MirrorTipConventions MirrorEndpointEvents
open ObtuseRationalWideFamily (layout source)
open ReflectingBranchCertificate (point)

inductive Example
  | four | eight | sixteen | twentyFour | thirtyTwo | fortyEight

def Example.width : Example → ℚ
  | .four => 4
  | .eight => 8
  | .sixteen => 16
  | .twentyFour => 24
  | .thirtyTwo => 32
  | .fortyEight => 48

def Example.vertical : Example → ℚ
  | .four => -17529/400000
  | .eight => -6783/400000
  | .sixteen => -28749/3200000
  | .twentyFour => -1267/200000
  | .thirtyTwo => -32077/6400000
  | .fortyEight => -11809/3200000

private def Example.pairs : Example → ℕ
  | .four => 54
  | .eight => 111
  | .sixteen => 224
  | .twentyFour => 337
  | .thirtyTwo => 450
  | .fortyEight => 676

private def Example.finish : Example → List (Fin 4)
  | .eight | .sixteen => [0]
  | _ => [0,1]

def Example.word (sample : Example) : List (Fin 4) :=
  (List.replicate sample.pairs [0,2]).flatten ++ sample.finish

def Example.length : Example → ℕ
  | .four => 110
  | .eight => 223
  | .sixteen => 449
  | .twentyFour => 676
  | .thirtyTwo => 902
  | .fortyEight => 1354

theorem Example.wide (sample : Example) : 1≤sample.width := by cases sample <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem Example.word_length (sample : Example) : sample.word.length=sample.length := by
  cases sample <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem Example.trace_checked (sample : Example) :
    trace sample.width sample.vertical sample.length=some sample.word := by
  cases sample <;> decide +kernel

theorem Example.escaped (sample : Example) :
    ∃ a, ClosedFollows (fun i => (layout sample.width sample.wide i).real) sample.word
      ⟨point (source sample.width),(-1,(sample.vertical:ℝ))⟩ a ∧ a.direction≠(0,0) ∧
        ∀ i t, ¬ClosedContact a (layout sample.width sample.wide i).real t :=
  (trace_sound sample.width sample.wide sample.vertical sample.length sample.trace_checked).2

#print axioms Example.trace_checked
#print axioms Example.escaped

end OMA.S_mo_286155.ObtuseWiderTraceExamples
