//! Read nix configuration by shelling out to `nix show-config --json`.

use color_eyre::eyre;
use hydra_programs::Program as _;
use std::collections::HashMap;

/// Cached nix configuration values.
#[derive(Debug, Clone)]
pub struct NixConfig {
    values: HashMap<String, serde_json::Value>,
    /// The `nix` they came from.
    nix: hydra_programs::NixPath,
}

impl NixConfig {
    /// Read nix configuration by running `nix show-config --json`.
    pub fn load() -> eyre::Result<Self> {
        let nix = hydra_programs::NixPath::locate()?;
        let output = std::process::Command::new(&nix)
            .args([
                "--extra-experimental-features",
                "nix-command",
                "show-config",
                "--json",
            ])
            .output()?;
        if !output.status.success() {
            eyre::bail!(
                "nix show-config failed: {}",
                str::from_utf8(&output.stderr).unwrap_or("Invalid UTF-8")
            );
        }
        let values: HashMap<String, serde_json::Value> = serde_json::from_slice(&output.stdout)?;
        Ok(Self { values, nix })
    }

    fn get_string(&self, key: &str) -> Option<String> {
        self.values
            .get(key)?
            .get("value")?
            .as_str()
            .map(String::from)
    }

    fn get_string_list(&self, key: &str) -> Vec<String> {
        self.values
            .get(key)
            .and_then(|v| v.get("value"))
            .and_then(|v| v.as_array())
            .map(|arr| {
                arr.iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect()
            })
            .unwrap_or_default()
    }

    fn get_bool(&self, key: &str) -> bool {
        self.values
            .get(key)
            .and_then(|v| v.get("value"))
            .and_then(serde_json::Value::as_bool)
            .unwrap_or(false)
    }

    pub fn system(&self) -> eyre::Result<String> {
        system_for_target(
            self.get_string("system"),
            std::env::consts::ARCH,
            std::env::consts::OS,
        )
    }

    #[must_use]
    pub fn extra_platforms(&self) -> Vec<String> {
        self.get_string_list("extra-platforms")
    }

    #[must_use]
    pub fn system_features(&self) -> Vec<String> {
        self.get_string_list("system-features")
    }

    #[must_use]
    pub fn substituters(&self) -> Vec<String> {
        self.get_string_list("substituters")
    }

    #[must_use]
    pub fn use_cgroups(&self) -> bool {
        self.get_bool("use-cgroups")
    }

    #[must_use]
    pub fn build_dir(&self) -> String {
        self.get_string("build-dir")
            .unwrap_or_else(|| "/tmp".to_owned())
    }

    #[must_use]
    pub fn nix_version(&self) -> String {
        std::process::Command::new(&self.nix)
            .arg("--version")
            .output()
            .ok()
            .and_then(|o| String::from_utf8(o.stdout).ok())
            .map(|s| s.trim().to_owned())
            .unwrap_or_default()
    }
}

fn system_for_target(configured: Option<String>, arch: &str, os: &str) -> eyre::Result<String> {
    if let Some(system) = configured {
        return Ok(system);
    }
    let kernel = match (arch, os) {
        ("x86_64" | "aarch64", "linux" | "freebsd") => os,
        ("x86_64" | "aarch64", "macos") => "darwin",
        _ => eyre::bail!(
            "Nix did not report a system and Hydra cannot infer one for Rust target {arch}-{os}. \
             Set Nix's system or the builder's systems explicitly."
        ),
    };
    Ok(format!("{arch}-{kernel}"))
}

#[cfg(test)]
mod tests {
    use super::system_for_target;

    #[test]
    fn configured_system_takes_precedence() -> color_eyre::eyre::Result<()> {
        assert_eq!(
            system_for_target(Some("riscv64-linux".to_owned()), "aarch64", "macos")?,
            "riscv64-linux"
        );
        assert_eq!(
            system_for_target(Some("riscv64-linux".to_owned()), "wasm32", "wasi")?,
            "riscv64-linux"
        );
        Ok(())
    }

    #[test]
    fn missing_system_uses_the_host_kernel() -> color_eyre::eyre::Result<()> {
        assert_eq!(system_for_target(None, "x86_64", "linux")?, "x86_64-linux");
        assert_eq!(
            system_for_target(None, "aarch64", "macos")?,
            "aarch64-darwin"
        );
        assert_eq!(system_for_target(None, "x86_64", "macos")?, "x86_64-darwin");
        assert_eq!(
            system_for_target(None, "x86_64", "freebsd")?,
            "x86_64-freebsd"
        );
        Ok(())
    }

    #[test]
    fn missing_system_rejects_unmapped_targets() {
        assert!(system_for_target(None, "x86_64", "windows").is_err());
        assert!(system_for_target(None, "x86", "linux").is_err());
    }
}
