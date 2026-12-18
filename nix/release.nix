{
  runCommand,
  omegyu,
  starter,
  lean,
  gnutar,
  gzip,
}:

# Use Lake's own platform-specific name. Pack only the clean library
# build, even when a developer has already built examples and tests.
runCommand "omegyu-${omegyu.version}-release"
  {
    nativeBuildInputs = [
      lean
      gnutar
      gzip
    ];
    LAKE_NO_CACHE = "1";
    meta.license = omegyu.meta.license;
  }
  ''
    mkdir "$out"
    export HOME=$TMPDIR
    export TAR_OPTIONS="--sort=name --mtime=@1 --owner=0 --group=0 --numeric-owner --mode=u+rwX,go+rX,go-w"
    tar -C ${omegyu.src} -czf "$out/omegyu-${omegyu.version}-src.tar.gz" .
    tar -C ${starter} -czf "$out/omegyu-${omegyu.version}-foundry.tar.gz" .
    cp -r ${omegyu} package
    chmod -R u+w package
    cd package
    cp LICENSE COPYRIGHT .lake/build/
    lake pack
    mv .lake/*.tar.gz "$out/"
  ''
