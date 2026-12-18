# Lake reads the archive only when an executable or evaluator imports OmegyuNative.
export OMEGYU_CURVES="@curves@/lib/libomegyu_curves.a"
export LEAN_CC="${LEAN_CC:-cc}"
addToSearchPath LIBRARY_PATH "@lean@/lib"
