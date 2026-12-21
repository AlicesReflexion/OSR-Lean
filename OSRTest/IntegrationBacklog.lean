module

public import OSR.Rubi.C3.S3_1_2.Proofs

meta import OSR.Rubi.C3.S3_1_2.Proofs

@[expose] public section

/-! Proof promotion for a previously unproved substitution rule. -/

#check OSR.Rubi.S3_1_2.rule2_nondegenerate_real
#check OSR.Rubi.S3_1_2.rule2_nondegenerate_counterexample_complex
#check OSR.Rubi.S3_1_2.rule7_nondegenerate_real
#check OSR.Rubi.S3_1_2.rule7_nondegenerate_complex

#guard (OSR.Registry.mappingAssurance OSR.Rubi.S3_1_2.rule7_nondegenerate.symbols .real).certifiable
#guard (OSR.Registry.mappingAssurance OSR.Rubi.S3_1_2.rule7_nondegenerate.symbols .complex).certifiable
