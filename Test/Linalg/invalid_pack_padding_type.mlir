// RUN: not veir-opt %s 2>&1 | filecheck %s
// RUN: %if mlir-min-23 %{ MLIR_INVALID %}

// The padding value of `linalg.pack` has the element type of the source.
"builtin.module"() ({
  "func.func"() <{function_type = (tensor<5x6xi32>, tensor<3x6x2xi32>, i32, i64, index) -> (), sym_name = "main"}> ({
  ^bb0(%u: tensor<5x6xi32>, %p: tensor<3x6x2xi32>, %c: i32, %f: i64, %i: index):
    %0 = "linalg.pack"(%u, %p, %f) <{inner_dims_pos = array<i64: 0>, operandSegmentSizes = array<i32: 1, 1, 1, 0>, static_inner_tiles = array<i64: 2>}> : (tensor<5x6xi32>, tensor<3x6x2xi32>, i64) -> tensor<3x6x2xi32>
    "func.return"() : () -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: linalg.pack: expected padding_value has i32 but got: i64
