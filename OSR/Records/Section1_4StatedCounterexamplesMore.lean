module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1_4StatedCounterexamplesMore

@[expose] public section

/-! # Records of `OSR.Rubi.Section1_4StatedCounterexamplesMore` -/

namespace OSR.Records.Section1_4StatedCounterexamplesMore

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_1_1_2.rubi1112r7, ruleDecl := ``Rubi.Section1_1_1_2.rubi1112r7,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1112r7_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_1_1_2.rubi1112r18, ruleDecl := ``Rubi.Section1_1_1_2.rubi1112r18,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1112r18_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_1_2_8.rubi1128r127, ruleDecl := ``Rubi.Section1_1_2_8.rubi1128r127,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1128r127_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_1_2_9.rubi1129r175, ruleDecl := ``Rubi.Section1_1_2_9.rubi1129r175,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1129r175_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_1_3_4.rubi1134r19, ruleDecl := ``Rubi.Section1_1_3_4.rubi1134r19,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1134r19_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_2.rubi1212r22, ruleDecl := ``Rubi.Section1_2_1_2.rubi1212r22,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1212r22_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_2.r1212c36, ruleDecl := ``Rubi.Section1_2_1_2.r1212c36,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.r1212c36_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_2.rubi1212r39, ruleDecl := ``Rubi.Section1_2_1_2.rubi1212r39,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1212r39_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r10, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r10,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1214r10_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r12, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r12,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1214r12_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r14, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r14,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1214r14_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r20, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r20,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1214r20_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_2_4.rubi1224r47, ruleDecl := ``Rubi.Section1_2_2_4.rubi1224r47,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi1224r47_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_2_4.r1224c53, ruleDecl := ``Rubi.Section1_2_2_4.r1224c53,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.r1224c53_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_2_1.rubi4121r7, ruleDecl := ``Rubi.Section4_1_2_1.rubi4121r7,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi4121r7_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_2_2.rubi4122r13, ruleDecl := ``Rubi.Section4_1_2_2.rubi4122r13,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi4122r13_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_9.rubi419r11, ruleDecl := ``Rubi.Section4_1_9.rubi419r11,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi419r11_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_9.rubi419r12, ruleDecl := ``Rubi.Section4_1_9.rubi419r12,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi419r12_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_9.rubi419r17, ruleDecl := ``Rubi.Section4_1_9.rubi419r17,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi419r17_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_9.rubi419r18, ruleDecl := ``Rubi.Section4_1_9.rubi419r18,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi419r18_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_9.rubi419r23, ruleDecl := ``Rubi.Section4_1_9.rubi419r23,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi419r23_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_9.rubi419r24, ruleDecl := ``Rubi.Section4_1_9.rubi419r24,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi419r24_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_11.rubi4111r15, ruleDecl := ``Rubi.Section4_1_11.rubi4111r15,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi4111r15_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_1_11.rubi4111r16, ruleDecl := ``Rubi.Section4_1_11.rubi4111r16,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi4111r16_counterexample_holdsF_real)] },
  { rule := Rubi.Section4_5_1_2.rubi4512r29, ruleDecl := ``Rubi.Section4_5_1_2.rubi4512r29,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_4StatedCounterexamplesMore.rubi4512r29_counterexample_holdsF_real)] }]

end OSR.Records.Section1_4StatedCounterexamplesMore
