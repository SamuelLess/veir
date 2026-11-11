// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// A tile size of `linalg.pack` is not zero.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<4x6xi32>, tensor<4x6x0xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<4x6xi32>, %p: tensor<4x6x0xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p) <{inner_dims_pos = array<i64: 1>, operandSegmentSizes = array<i32: 1, 1, 0, 0>, static_inner_tiles = array<i64: 0>}> : (tensor<4x6xi32>, tensor<4x6x0xi32>) -> tensor<4x6x0xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: invalid zero tile factor
