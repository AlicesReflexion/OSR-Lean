module

public import OSR.Rubi.C1.S1_1_3_4.Proofs1
public import OSR.Rubi.C1.S1_1_3_4.Proofs4
public import OSR.Semantics

meta import OSR.Rubi.C1.S1_1_3_4.Proofs1
meta import OSR.Rubi.C1.S1_1_3_4.Proofs4
meta import OSR.Semantics

@[expose] public section

/-! Tests for the order-free variant of RUBI 1.1.3.4 #28. -/

open OSR OSR.Calculus

#check OSR.Rubi.S1_1_3_4.rule11_orderFree_real
#check OSR.Rubi.S1_1_3_4.rule11_orderFree_complex
#check OSR.Rubi.S1_1_3_4.rubi1134r16OriginalConditions_imply_OrderFree

#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.id == "integration.rubi_1_1_3_4_r16_order_free"
#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.body == OSR.Rubi.S1_1_3_4.rule11_nondegenerate.body
#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.result == OSR.Rubi.S1_1_3_4.rule11_nondegenerate.result
#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.integrals == OSR.Rubi.S1_1_3_4.rule11_nondegenerate.integrals
#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.independent == OSR.Rubi.S1_1_3_4.rule11_nondegenerate.independent
#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.legacyId == OSR.Rubi.S1_1_3_4.rule11_nondegenerate.legacyId
#guard OSR.Rubi.S1_1_3_4.rule11_nondegenerate.conditions.contains OSR.Rubi.S1_1_3_4.rubi1134r16Denominator
#guard OSR.Rubi.S1_1_3_4.rule11_nondegenerate.conditions.contains OSR.Rubi.S1_1_3_4.rubi1134r16ExponentCondition
#guard OSR.Rubi.S1_1_3_4.rule11_orderFree.conditions.length == 2
#guard !(OSR.Rubi.S1_1_3_4.rule11_orderFree.symbols.contains ⟨"relation1", "gt"⟩)
#guard (OSR.Registry.mappingAssurance OSR.Rubi.S1_1_3_4.rule11_orderFree.symbols .complex).certifiable

#check OSR.Rubi.S1_1_3_4.rule22_orderFree_real
#check OSR.Rubi.S1_1_3_4.rule22_orderFree_complex
#check OSR.Rubi.S1_1_3_4.rubi1134r27OriginalConditions_imply_OrderFree

#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.id == "integration.rubi_1_1_3_4_r27_order_free"
#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.body == OSR.Rubi.S1_1_3_4.rule22_nondegenerate.body
#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.result == OSR.Rubi.S1_1_3_4.rule22_nondegenerate.result
#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.integrals == OSR.Rubi.S1_1_3_4.rule22_nondegenerate.integrals
#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.independent == OSR.Rubi.S1_1_3_4.rule22_nondegenerate.independent
#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.legacyId == OSR.Rubi.S1_1_3_4.rule22_nondegenerate.legacyId
#guard OSR.Rubi.S1_1_3_4.rule22_nondegenerate.conditions.contains OSR.Rubi.S1_1_3_4.rubi1134r27Denominator
#guard OSR.Rubi.S1_1_3_4.rule22_orderFree.conditions.length == 1
#guard !(OSR.Rubi.S1_1_3_4.rule22_orderFree.symbols.contains ⟨"relation1", "gt"⟩)
#guard (OSR.Registry.mappingAssurance OSR.Rubi.S1_1_3_4.rule22_orderFree.symbols .complex).certifiable

#check OSR.Rubi.S1_1_3_4.rule23_orderFree_real
#check OSR.Rubi.S1_1_3_4.rule23_orderFree_complex
#check OSR.Rubi.S1_1_3_4.rubi1134r28OriginalConditions_imply_OrderFree

#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.id == "integration.rubi_1_1_3_4_r28_order_free"
#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.body == OSR.Rubi.S1_1_3_4.rule23_nondegenerate.body
#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.result == OSR.Rubi.S1_1_3_4.rule23_nondegenerate.result
#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.integrals == OSR.Rubi.S1_1_3_4.rule23_nondegenerate.integrals
#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.independent == OSR.Rubi.S1_1_3_4.rule23_nondegenerate.independent
#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.legacyId == OSR.Rubi.S1_1_3_4.rule23_nondegenerate.legacyId
#guard OSR.Rubi.S1_1_3_4.rule23_nondegenerate.conditions.contains OSR.Rubi.S1_1_3_4.rubi1134r28Denominator
#guard OSR.Rubi.S1_1_3_4.rule23_orderFree.conditions.length == 1
#guard !(OSR.Rubi.S1_1_3_4.rule23_orderFree.symbols.contains ⟨"relation1", "gt"⟩)
#guard (OSR.Registry.mappingAssurance OSR.Rubi.S1_1_3_4.rule23_orderFree.symbols .complex).certifiable
#guard !(OSR.Registry.mappingAssurance OSR.Rubi.S1_1_3_4.rule23_nondegenerate.symbols .complex).certifiable

#check OSR.Rubi.S1_1_3_4.listRule29_orderFree_real
#check OSR.Rubi.S1_1_3_4.listRule29_orderFree_complex
#check OSR.Rubi.S1_1_3_4.rubi1134r29OriginalConditions_imply_OrderFree

#guard OSR.Rubi.S1_1_3_4.listRule29_orderFree.id == "integration.rubi_1_1_3_4_r29_order_free"
#guard OSR.Rubi.S1_1_3_4.listRule29_orderFree.body == OSR.Rubi.S1_1_3_4.listRule29_nondegenerate.body
#guard OSR.Rubi.S1_1_3_4.listRule29_orderFree.result == OSR.Rubi.S1_1_3_4.listRule29_nondegenerate.result
#guard OSR.Rubi.S1_1_3_4.listRule29_orderFree.integrals == OSR.Rubi.S1_1_3_4.listRule29_nondegenerate.integrals
#guard OSR.Rubi.S1_1_3_4.listRule29_orderFree.independent == OSR.Rubi.S1_1_3_4.listRule29_nondegenerate.independent
#guard OSR.Rubi.S1_1_3_4.listRule29_orderFree.legacyId == OSR.Rubi.S1_1_3_4.listRule29_nondegenerate.legacyId
#guard !(OSR.Rubi.S1_1_3_4.listRule29_orderFree.symbols.contains ⟨"relation1", "gt"⟩)
#guard (OSR.Registry.mappingAssurance OSR.Rubi.S1_1_3_4.listRule29_orderFree.symbols .complex).certifiable
