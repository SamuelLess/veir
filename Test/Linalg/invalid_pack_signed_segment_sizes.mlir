// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: MLIR_INVALID

// `operandSegmentSizes` is a signless i32 dense array, as in `verifyOperandSegmentSizes`.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x6xi32>, tensor<2x6x2xi32>) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<4x6xi32>, %p: tensor<2x6x2xi32>):
    %0 = "linalg.pack"(%u, %p) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<si32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<4x6xi32>, tensor<2x6x2xi32>) -> tensor<2x6x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: expected 'operandSegmentSizes' to be an i32 dense array attribute
